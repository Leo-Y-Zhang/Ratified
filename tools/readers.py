"""Do other programs read the files that Ratified accepts as the same thing?

    python tools/readers.py <drat-trim reading binary> <directory with files>...

`Ratified/Parse.lean` accepts one plain grammar, and says that a file inside it
leaves no program a choice. This puts the claim to the test. Every file is read
by Ratified, by drat-trim's own parser (tools/drat_trim_reading.c) and by three
readers in the style of Python programs. The files are those in the directories,
the pairs of bytes in CASES, and random damage to small files.

It fails when Ratified accepts a file and somebody else reads something else. It
also fails when that hardly ever could have happened: too few files accepted, or
too few of the refused ones that others do read in two ways.
"""

import collections
import concurrent.futures
import io
import os
import random
import re
import subprocess
import sys
import tempfile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FORMULAS = 1500
PROOFS = 1000

# Until December 2026 Ratified accepted all but the two with `%` and with the
# wrong header, and the programs below read them in another way.
CASES = [
    b"1 0\np cnf 1 2\n-1 0\n",
    b"p cnf 10 2\n010 0\n-10 0\n",
    b"p cnf 12 2\n1_2 0\n-12 0\n",
    b"p cnf 2 2\n1 0\n-1\nc hi\r2\n0\n",
    b"c was cnf 1 1\np cnf 1 2\n1 0\n-1 0\n",
    b"p cnf 1 2\n1 0 -1 0\n",
    b"p cnf 2 1\n1\n2 0\n",
    b"p cnf 1 2\n1 0\nc hi\x0c-1 0\n-1 0\n",
    b"p cnf 1 1\n1 0\n%\n0\n",
    b"p cnf 2 1\n1 2 0\n0\n",
    b"p cnf 4294967298 2\n4294967298 0\n-2 0\n",
    b"p cnf 1 1\n1 0\n c\n",
]

DAMAGE = [
    b" ", b"\t", b"\n", b"\r", b"\r\n", b"\x0b", b"\x0c", b"\x1a", b"\x1e", b"\x00",
    b"\x85", b"\xc2\x85", b"\xe2\x80\xa8", b"\xef\xbb\xbf", b"0", b"1", b"-", b"+", b"_",
    b" 0 ", b" 0\n", b"0x", b"01 ", b"4294967298 ", b"c", b"c ", b"\nc 1 0\n", b"c\r1 0\n",
    b"cnf ", b"\nc cnf 1 1\n", b"\nc old cnf 1 1\n", b"\nc a cnf\n", b"\n c\n", b"p cnf 2 2\n", b"%\n0\n",
    b"d ", b"d 0\n", b"\nd 1 0\n",
]


def as_text(data):
    """The way `open(path)` gives it to a program, whatever the bytes are."""
    return io.TextIOWrapper(io.BytesIO(data), encoding="latin-1").read()


def pysat(data):
    """The Python reader of PySAT, pysat/formula.py, `CNF.from_fp`."""
    clauses = []
    for line in as_text(data).split("\n"):
        line = line.rstrip()
        if line and line[0] not in "cp":
            clauses.append([int(word) for word in line.split()[:-1]])
    return clauses


def sympy(data):
    """SymPy, sympy/logic/utilities/dimacs.py, `load`. It loses empty clauses."""
    clauses = []
    for line in as_text(data).split("\n"):
        if re.match(r"c.*", line) or re.match(r"p\s*cnf\s*(\d*)\s*(\d*)", line):
            continue
        literals = [int(word) for word in line.split(" ") if word != ""]
        if any(literals):
            clauses.append([literal for literal in literals if literal])
    return clauses


def words(data):
    """The short script everybody writes: lines, words, and a clause up to each 0."""
    clauses, clause = [], []
    for line in as_text(data).splitlines():
        if line.lstrip()[:1] in ("c", "p"):
            continue
        for word in line.split():
            if int(word):
                clause.append(int(word))
            else:
                clauses.append(clause)
                clause = []
    return clauses + ([clause] if clause else [])


def attempt(reader, data):
    try:
        return normal(reader(data))
    except ValueError:
        return None


def normal(clauses):
    """drat-trim sorts a clause and drops repeated literals, so all are compared so."""
    return [tuple(sorted(set(clause))) for clause in clauses]


def numbers(text):
    """`1 -2 0 0` as [[1, -2], []]."""
    clauses, clause = [], []
    for word in text.split():
        if word == "0":
            clauses.append(clause)
            clause = []
        else:
            clause.append(int(word))
    return clauses


def steps(text):
    """`a 1 0 d 1 0` as [("a", (1,)), ("d", (1,))]."""
    kinds = [word for word in text.split() if word in "ad"]
    return list(zip(kinds, normal(numbers(re.sub("[ad]", " ", text)))))


def effective(formula, proof):
    """drat-trim leaves out a deletion of a clause that is not there."""
    held = collections.Counter(formula)
    kept = []
    for kind, clause in proof:
        if kind == "d" and not held[clause]:
            continue
        held[clause] += 1 if kind == "a" else -1
        kept.append((kind, clause))
    return kept


def damaged(rng, data):
    for _ in range(rng.choice([0, 1, 1, 2, 3])):
        place = rng.randrange(len(data) + 1)
        if rng.random() < 0.3:
            data = data[:place] + data[place + 1:]
        else:
            data = data[:place] + rng.choice(DAMAGE) + data[place:]
    return data


def clause_text(rng):
    size = rng.choice([0, 1, 1, 2, 2, 3])
    chosen = [rng.choice(["", "-"]) + str(rng.choice([1, 2, 3, 8, 10])) for _ in range(size)]
    return " ".join(chosen + ["0"])


def files(rng):
    """Pairs of a formula and a proof: one of the two is damaged, the other plain."""
    for number, case in enumerate(CASES):
        yield "case{:04}".format(number), case, b"0\n"
    for number in range(FORMULAS + PROOFS):
        clauses = [clause_text(rng) for _ in range(rng.randrange(1, 5))]
        lines = ["p cnf 10 {}".format(len(clauses))] + clauses
        if rng.random() < 0.5:
            lines.insert(rng.randrange(len(lines) + 1), "c a comment 1 0")
        end = rng.choice(["\n", "\n", "\r\n"])
        formula = "".join(line + end for line in lines).encode()
        moves = clauses + [clause_text(rng) for _ in range(4)]
        proof = [rng.choice(moves) for _ in range(rng.randrange(1, 6))]
        proof = [rng.choice(["", "d "]) * (move != "0") + move for move in proof]
        proof = "".join(line + end for line in proof).encode()
        if number < FORMULAS:
            formula = damaged(rng, formula)
        else:
            proof = damaged(rng, proof)
        yield "made{:04}".format(number), formula, proof


def drat_trim(binary, formula, proof):
    run = subprocess.run([binary, formula, proof], capture_output=True, timeout=120)
    found = re.search(rb"\nformula (.*)\nproof (.*)\n$", run.stdout)
    if run.returncode or not found:
        return None, None
    return normal(numbers(found[1].decode())), steps(found[2].decode())


def main():
    if len(sys.argv) < 3:
        print(__doc__, file=sys.stderr)
        return 2
    binary = os.path.abspath(sys.argv[1])
    with tempfile.TemporaryDirectory() as folder:
        pairs = {}
        for name, formula, proof in files(random.Random(2026)):
            pairs[name] = (os.path.join(folder, name + ".cnf"), os.path.join(folder, name + ".drat"))
            for path, data in zip(pairs[name], (formula, proof)):
                with open(path, "wb") as handle:
                    handle.write(data)
        given = 0
        for directory in sys.argv[2:]:
            for name in sorted(os.listdir(directory)):
                base = os.path.join(directory, name[:-4])
                if name.endswith(".cnf") and os.path.exists(base + ".drat"):
                    pairs[base] = (base + ".cnf", base + ".drat")
                    given += 1

        ratified = {}
        for directory in [folder] + sys.argv[2:]:
            out = subprocess.run(
                ["lake", "env", "lean", "--run", "tools/Reading.lean", os.path.abspath(directory)],
                cwd=REPO, check=True, stdout=subprocess.PIPE).stdout
            for line in out.decode("utf-8").split("\n")[:-1]:
                name, verdict, rest = line.split("\t", 2)
                ratified[os.path.join(directory, name)] = rest if verdict == "read" else None

        with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
            theirs = dict(zip(pairs, pool.map(lambda pair: drat_trim(binary, *pair), pairs.values())))

        wrong = []
        count = collections.Counter()
        for name, (formula_path, proof_path) in pairs.items():
            with open(formula_path, "rb") as handle:
                data = handle.read()
            formula, proof = ratified[formula_path], ratified[proof_path]
            others = {reader.__name__: attempt(reader, data) for reader in (pysat, sympy, words)}
            # With a proof that it takes for a binary one, drat-trim no longer knows
            # comments, and reads each one in the formula as empty clauses. Every
            # such proof is refused here, or has no steps, so there is no verdict.
            others["drat-trim"] = theirs[name][0] if proof else None
            if formula is None:
                count["formulas refused"] += 1
                known = [r for r in others.values() if r is not None]
                known = [[c for c in r if c] for r in known]
                count["of them read in two ways by the others"] += any(r != known[0] for r in known)
                continue
            count["formulas read"] += 1
            mine = normal(numbers(formula))
            if not proof:
                del others["drat-trim"]
            for reader, reading in others.items():
                if reader == "sympy":
                    same = reading == [clause for clause in mine if clause]
                else:
                    same = reading == mine
                # A program that gives up has not read another formula. PySAT and
                # SymPy do so when the header is indented, drat-trim must not.
                if reading is None and reader != "drat-trim":
                    count["given up by " + reader] += 1
                elif not same:
                    wrong.append((name, reader, data, mine, reading))
            if proof is None:
                count["proofs refused"] += 1
                continue
            count["proofs read"] += 1
            if theirs[name][1] is not None and theirs[name][1] != effective(mine, steps(proof)):
                with open(proof_path, "rb") as handle:
                    wrong.append((name, "drat-trim", handle.read(), steps(proof), theirs[name][1]))

    for name, reader, data, mine, reading in wrong[:20]:
        print("{}: {} reads {!r}\n  as    {}\n  here  {}".format(
            os.path.basename(name), reader, data[:200], (reading or ["nothing"])[:9], mine[:9]))
    for what in sorted(count):
        print("{:6} {}".format(count[what], what))
    print("{:6} files with a proof in the given directories".format(given))
    print("{:6} read as something else by another program".format(len(wrong)))
    enough = (
        count["formulas read"] >= 500
        and count["proofs read"] >= 300
        and count["of them read in two ways by the others"] >= 100
        and given > 0
    )
    if not enough:
        print("too few files to say anything", file=sys.stderr)
    return 0 if enough and not wrong else 1


if __name__ == "__main__":
    raise SystemExit(main())
