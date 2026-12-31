# Principles
Checked: 2026-12-31

One page for the next person who changes this code, and for anyone asked to explain it.

## Product principles
- One promise: when `checkProof` returns true, the formula has no satisfying assignment. It holds for every formula and
  every list of steps, and Lean's kernel has checked it.
- The function in the theorem is the function that the command line runs. There is no second, faster copy.
- It says nothing about Refute, the Rust checker. The two are compared on nine pairs of files, and that is all.
- It may refuse a good proof. It may be slow. Neither is hidden, and neither makes a wrong refutation possible.
- The reader of the files and Lean's compiler are not covered by the theorem.

## Design principles
- Only Lean core, no library, so that the whole argument can be read here, `lakefile.toml`.
- Lists and plain scans instead of the data structures of a fast checker. The set of clauses that a RAT step must look at
  is a filter over the formula, so that it cannot miss one, `Ratified/RAT.lean`.
- Propagation gets a limited number of rounds. When they run out, there is no conflict and the step is refused,
  `Ratified/Propagate.lean`. They never run out too early, `Ratified/RUP.lean::theorem fuelFor_enough`.
- What is trusted is written down as a test: the axioms of the main theorems are part of the build, `Ratified/Audit.lean`.
- A file that could not be read is exit code 2 and never a verdict, `Main.lean`.
- One plain grammar for the files, written down at the top of `Ratified/Parse.lean`. What is outside it is refused, also
  when a guess would have been right. It is narrower than DIMACS: a clause over two lines is legal there and refused here.

## Threat model
Worth protecting: the words `s VERIFIED`. Who could do harm: a solver with a fault, or a person who sends a proof that is
none. The proof file needs no trust at all, since the theorem holds for every list of steps. The formula file does: if it
is read as another formula, the verdict is about that one. Left out on purpose: a file made to run very long.

| What could go wrong | What stops it | Proof |
| :-- | :-- | :-- |
| The main theorem rests on a new axiom or on an unfinished proof, and the build still ends well | The list of axioms is compared at every build. With `checkProof_sound` taken from an axiom the build failed | `Ratified/Audit.lean::print axioms Ratified.checkProof_sound` |
| An unfinished proof that nothing uses yet gets in | The build fails on every warning, and CI adds such a proof and expects the build to fail | `.github/workflows/ci.yml::an unfinished proof got through` |
| A RAT step does not look at every clause that holds the opposite literal, the classic fault of real checkers | The soundness proof needs all of them. With the set cut short it does not compile | `Ratified/RAT.lean::theorem isRAT_sound` |
| A proof that ends without the empty clause is accepted | The induction over the steps does not close | `Ratified/Proof.lean::theorem checkProof_sound` |
| The words are defined wrongly, so that every formula counts as unsatisfiable and the theorem says nothing | One formula is proved satisfiable with its model, and that no list of steps ever refutes it | `Ratified/Examples.lean::_sat : Satisfiable`, `Ratified/Examples.lean::_never_refuted` |
| Propagation stops too early and good proofs are refused. No soundness theorem sees this: with no rounds at all each of them still compiled | A theorem of its own, and small examples that must be accepted | `Ratified/RUP.lean::theorem fuelFor_enough`, `Ratified/Examples.lean::guard checkProof`, `tools/fixtures.sh` |
| A file that is missing gets the exit code of a bad proof | One of the cases names a pair that does not exist and expects code 2 | `fixtures/EXPECTED::unreadable_input_has_no_verdict` |
| The number of rounds that `fuelFor` gives is too small for some formula, and a good proof is refused | Proved for every formula and clause: each round leaves fewer literals on variables that are still open, and there are more rounds than literals. When a clause is refused, nothing was left to propagate | `Ratified/Propagate.lean::theorem propagate_finished`, `Ratified/RUP.lean::theorem fuelFor_enough` |
| The formula file is read as another formula. `p cnf 2 1`, then `1 2 0`, then a line with only `0`: the header says one clause, which can be satisfied, and the file holds two. Until December 2026 this gave `s VERIFIED` | A header has to be right about the number of clauses, or there is no verdict and exit code 2. The reader is still not covered by the theorem | `fixtures/EXPECTED::unreadable/header_hides_a_clause`, run by `tools/fixtures.sh` |
| Another program reads another formula from the same bytes, one that has a model. `010` is 8 for `drat-trim`, a clause in front of the header is skipped by it, a carriage return ends a comment for Python. Until December 2026 all three gave `s VERIFIED` | Only the grammar at the top of `Ratified/Parse.lean` is accepted. CI compares the reading of accepted files with `drat-trim`'s own parser and three Python readers. That is a test on some 2,500 files, not a proof, and a program with rules of its own can still differ: SymPy drops an empty clause | `Ratified/ParseExamples.lean::guard refuses`, `tools/readers.py`, `fixtures/EXPECTED::unreadable/number_with_a_leading_zero` |
