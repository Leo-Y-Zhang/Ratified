/-
DIMACS and DRAT readers.

**Nothing in this file is verified.** It is the boundary of the development: the
theorems in the other modules are about `checkProof` applied to Lean values, and
this is what turns bytes into those values. A bug here is a bug no theorem in
this repository excludes, which is why the readers fail loudly rather than
skipping what they cannot understand — a reader that silently dropped a
malformed clause would make the verdict meaningless while still printing it.

The proved part starts the moment `parseCnf` and `parseDrat` return.

## What is accepted

A verdict is about the formula that was read here. It is worth nothing to
somebody whose program reads another formula from the same file, so one plain
grammar is accepted in which programs have no choice, and all else is refused
with the number of the line.

Both files:

* A line holds printable ASCII, codes 32 to 126, and tabs. This goes for comments
  too.
* A line ends with a line feed, or with a carriage return and a line feed.
* Blanks separate the words of a line. More of them, blanks at either end of a
  line, and empty lines mean nothing.
* A number is `0`, or a digit from 1 to 9 with digits behind it, up to
  2147483647. A literal is a number other than `0`, or one with a `-` in front.
* A clause is one line: its literals, then `0`.

A formula:

* One header, `p cnf <variables> <clauses>`, on a line of its own, in front of
  the first clause. It is right: there are as many clauses as it says, and no
  variable above the number it gives.
* A line whose very first character is `c` is a comment and may stand anywhere,
  but blanks in front of the `c` are refused. In front of the header no comment
  holds a word that begins with `cnf` and has a number behind it.
* After the last clause only comments and empty lines. The last line may lack
  its line end.

A proof:

* Each line is a step: a clause, which is added, or `d` and a clause that is not
  empty, which is deleted. There are no comments and no tabs.
* Every line has its line end, the last one too.

## Who would read the rest in another way

* `010` is 8 for `drat-trim`, which reads with C's `%i`, and 10 for Python. `1_0`
  is 10 for Python; `drat-trim` sees 1 and drops the rest of the line. A number
  that does not fit 32 bits becomes another one in C.
* A carriage return alone ends a line for Python and not for C. So do a form feed
  and others where Python's `splitlines` is used, among them U+0085, and which
  bytes stand for that depends on the encoding.
* `drat-trim` skips whatever stands in front of the header, clauses too, and takes
  the first `cnf` with a number behind it for the header, in a comment too.
* PySAT's reader in Python and SymPy take each line for one clause, wherever the
  `0` is. For PySAT ` c` is an empty clause, because it looks for the `c` in the
  first column only. SymPy also leaves out an empty clause, and no grammar can prevent that.
* Old SATLIB files end with `%` and `0`. `drat-trim` stops before them, for PySAT
  they are two more clauses, and both of them empty.
* For `drat-trim`, `d 0` deletes the clause on the next line. A proof with a tab
  or a letter other than `c` and `d` in its first twelve bytes, or with only one
  byte, is a binary proof to it.

`Ratified.ParseExamples` has an example for each rule. `tools/readers.py` gives
2,500 files to `drat-trim`'s own parser and to three Python readers,
and fails when one that is accepted here is something else to them.
-/
import Ratified.Proof

namespace Ratified.Parse

open Ratified

/-- The words of a line, at blanks and tabs. Written out rather than taken from
the string library so that the reader does not move under a toolchain bump. -/
private def splitWords : List Char → List Char → List (List Char) → List (List Char)
  | [], word, found => (if word.isEmpty then found else word.reverse :: found).reverse
  | c :: rest, word, found =>
      if c == ' ' || c == '\t' then
        splitWords rest [] (if word.isEmpty then found else word.reverse :: found)
      else
        splitWords rest (c :: word) found

/-- The words of a line, when it holds only characters that may stand there.
`ended` says that a line feed ends the line. Only then may a carriage return
stand in front of it. -/
private def wordsOf (ended : Bool) (line : String) : Except String (List (List Char)) := do
  let whole := line.toList
  let chars := if ended && whole.getLast? == some '\r' then whole.dropLast else whole
  if chars.contains '\r' then
    throw "a carriage return with no line feed behind it"
  if let some c := chars.find? (fun c => c != '\t' && (c.toNat < 32 || 126 < c.toNat)) then
    throw s!"the character with code {c.toNat}, and only printable ASCII may stand in a line"
  let words := splitWords chars [] []
  if (chars.head?.any fun c => c == ' ' || c == '\t') && (words.headD []).head? == some 'c' then
    throw "blanks in front of a comment, and its 'c' has to be the first character"
  return words

/-- Go through the lines of a file. `step` gets what was read so far and the
words of the next line. What it refuses is given the number of the line. -/
private def overLines {σ : Type} (text : String) (start : σ)
    (step : σ → List (List Char) → Except String σ) : Except String σ := do
  let lines := text.splitOn "\n"
  let last := lines.length
  let mut seen := start
  let mut number := 0
  for line in lines do
    number := number + 1
    match wordsOf (number != last) line with
    | .error why => throw s!"line {number}: {why}"
    | .ok words =>
        match step seen words with
        | .error why => throw s!"line {number}: {why}"
        | .ok next => seen := next
  return seen

/-- The largest number that is the same in every program: C's `int` ends here. -/
private def largest : Nat := 2147483647

private def number? : List Char → Option Nat
  | ['0'] => some 0
  | digits =>
      -- No number up to `largest` has more than ten digits.
      if digits.isEmpty || digits.head? == some '0' || 10 < digits.length
          || !digits.all Char.isDigit then
        none
      else
        let value := digits.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
        if value ≤ largest then some value else none

/-- DIMACS numbering: positive is the variable, negative its complement. Zero is
the terminator and no literal. -/
private def literal? (word : List Char) : Option Lit :=
  let (digits, polarity) :=
    match word with
    | '-' :: digits => (digits, false)
    | digits => (digits, true)
  match number? digits with
  | some 0 => none
  | some v => some ⟨v, polarity⟩
  | none => none

/-- A clause: literals, and a `0` that is the last word. -/
private def clauseOf (words : List (List Char)) : Except String Clause := do
  let mut lits : Array Lit := #[]
  let mut ended := false
  for word in words do
    if ended then
      throw s!"{String.ofList word} after the 0 that ends the clause"
    else if word == ['0'] then
      ended := true
    else
      match literal? word with
      | some l => lits := lits.push l
      | none => throw s!"not a literal: {String.ofList word}"
  if !ended then
    throw "the 0 that ends a clause is not on its line"
  return lits.toList

/-- Would C's `%i` find a number at the start of this? -/
private def beginsNumber : List Char → Bool
  | '-' :: c :: _ => c.isDigit
  | '+' :: c :: _ => c.isDigit
  | c :: _ => c.isDigit
  | [] => false

/-- Does a comment hold what `drat-trim` takes for the header: a word that begins
with `cnf`, with a number behind it, after a blank or without one? -/
private def namesHeader : List (List Char) → Bool
  | [] => false
  | ('c' :: 'n' :: 'f' :: []) :: rest => beginsNumber (rest.headD []) || namesHeader rest
  | ('c' :: 'n' :: 'f' :: more) :: rest => beginsNumber more || namesHeader rest
  | _ :: rest => namesHeader rest

/-- What was read of a formula so far: the numbers in the header, and the
clauses. -/
private structure Seen where
  header : Option (Nat × Nat) := none
  clauses : Array Clause := #[]

private def cnfLine (seen : Seen) (words : List (List Char)) : Except String Seen := do
  match words with
  | [] => return seen
  | ('c' :: _) :: _ =>
      if seen.header.isNone && namesHeader words then
        throw "a comment that can be taken for the header, 'cnf' and a number"
      return seen
  | ('p' :: _) :: _ =>
      if seen.header.isSome then
        throw "a second header"
      match words with
      | [['p'], ['c', 'n', 'f'], variables, clauses] =>
          match number? variables, number? clauses with
          | some v, some c => return { seen with header := some (v, c) }
          | _, _ => throw "expected 'p cnf <variables> <clauses>' with two plain numbers"
      | _ => throw "expected 'p cnf <variables> <clauses>'"
  | ('%' :: _) :: _ =>
      throw "a '%'. Old SATLIB files end with a line '%' and a line '0': take both away"
  | _ =>
      match seen.header with
      | none => throw "a clause in front of the header 'p cnf <variables> <clauses>'"
      | some (variables, _) =>
          let clause ← clauseOf words
          if let some l := clause.find? (fun l => variables < l.var) then
            throw s!"variable {l.var}, and the header declares {variables}"
          return { seen with clauses := seen.clauses.push clause }

/-- Read a DIMACS CNF formula, in the grammar at the top of this file.

A header that is wrong is no small matter. The file `p cnf 2 1`, `1 2 0`, `0`
declares one clause, which has a model, and holds two, the second of them empty.
Somebody who reads the header and somebody who reads to the end have two
different formulas in front of them, so there is no verdict to give. -/
def parseCnf (text : String) : Except String Formula := do
  let seen ← overLines text ({} : Seen) cnfLine
  match seen.header with
  | none => throw "there is no header 'p cnf <variables> <clauses>'"
  | some (_, count) =>
      if count != seen.clauses.size then
        throw s!"the header declares {count} clauses and the file holds {seen.clauses.size}"
      return seen.clauses.toList

private def dratLine (steps : Array Step) (words : List (List Char)) :
    Except String (Array Step) := do
  match words with
  | [] => return steps
  | ('c' :: _) :: _ => throw "a comment, and a proof holds only steps"
  | ['d'] :: rest =>
      match ← clauseOf rest with
      | [] => throw "a deletion of the empty clause"
      | clause => return steps.push (.del clause)
  | _ => return steps.push (.add (← clauseOf words))

/-- Read a DRAT proof, in the grammar at the top of this file.

One step per line, which is what solvers and `drat-trim` write. A leading `d`
makes the line a deletion; a bare `0` is the addition of the empty clause, which
is how a refutation ends. -/
def parseDrat (text : String) : Except String (List Step) := do
  if text.toList.contains '\t' then
    throw "a tab, and the words of a proof are separated by blanks"
  if (text.toList.getLast?.any (· != '\n')) then
    throw "the last line has no line end, so the proof may have been cut off"
  return (← overLines text #[] dratLine).toList

end Ratified.Parse
