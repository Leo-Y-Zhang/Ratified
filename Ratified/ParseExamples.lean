/-
What the readers accept and what they refuse, one line for each rule of the
grammar in `Ratified.Parse`.

Nothing here is a theorem: the readers are not verified. Every `#guard` is run by
Lean's evaluator when the project is built, so a rule that is dropped fails the
build. `tools/readers.py` asks the other half of the question, whether other
programs read the accepted files as the same formula.
-/
import Ratified.Examples
import Ratified.Parse

namespace Ratified.Parse

private def reads (text : String) (formula : Formula) : Bool :=
  match parseCnf text with
  | .ok found => decide (found = formula)
  | .error _ => false

private def refuses (text : String) : Bool :=
  match parseCnf text with
  | .ok _ => false
  | .error _ => true

private def readsProof (text : String) (steps : List Step) : Bool :=
  match parseDrat text with
  | .ok found => decide (found = steps)
  | .error _ => false

private def refusesProof (text : String) : Bool :=
  match parseDrat text with
  | .ok _ => false
  | .error _ => true

private def says {α : Type} (found : Except String α) (why : String) : Bool :=
  match found with
  | .ok _ => false
  | .error reason => reason == why

/-! ### Formulas that are read -/

#guard reads "p cnf 2 2\n1 -2 0\n2 0\n" [[pos 1, neg 2], [pos 2]]
#guard reads "p cnf 2 2\r\n1 -2 0\r\n2 0\r\n" [[pos 1, neg 2], [pos 2]]
#guard reads "p cnf 2 2\n1 -2 0\n2 0" [[pos 1, neg 2], [pos 2]]
#guard reads "\np  cnf\t2  2 \n\n 1\t-2  0 \n   \n2 0\n\n" [[pos 1, neg 2], [pos 2]]
#guard reads "c\nc a cnf file\nc-----\np cnf 1 1\nc cnf 5 5\n1 0\nc the end\n" [[pos 1]]
#guard reads "p cnf 1 1\n1 1 -1 0\n" [[pos 1, pos 1, neg 1]]
#guard reads "p cnf 0 1\n0\n" [[]]
#guard reads "p cnf 3 0\n" []
#guard reads "p cnf 2147483647 1\n-2147483647 0\n" [[neg 2147483647]]

/-! ### The header: one, in front of the clauses, and right -/

#guard refuses "1 0\n-1 0\n"
#guard refuses ""
#guard refuses "1 0\np cnf 1 2\n-1 0\n"
#guard refuses "p cnf 1 1\np cnf 1 1\n1 0\n"
#guard refuses "p cnf 2 1\n1 2 0\n0\n"
#guard refuses "p cnf 1 3\n1 0\n-1 0\n"
#guard refuses "p cnf 1 1\n2 0\n"
#guard refuses "p cnf 1\n1 0\n"
#guard refuses "p cnf 1 1 1 0\n"
#guard refuses "p cnf 01 1\n1 0\n"
#guard refuses "p cnf 1 +1\n1 0\n"
#guard refuses "pcnf 1 1\n1 0\n"
#guard refuses "p cnf\n1 1\n1 0\n"
#guard refuses "p cnf 4294967297 1\n1 0\n"
-- `drat-trim` takes the first `cnf` with a number behind it for the header.
#guard refuses "c was cnf 1 1\np cnf 1 2\n1 0\n-1 0\n"
#guard refuses "c was cnf1 1\np cnf 1 2\n1 0\n-1 0\n"
#guard refuses "cnf -1 1\np cnf 1 2\n1 0\n-1 0\n"
-- PySAT's reader in Python looks for the `c` in the first column only.
#guard refuses "p cnf 1 1\n1 0\n c\n"
#guard refuses "\tc--\np cnf 1 1\n1 0\n"

/-! ### Numbers: every program has to see the same one -/

#guard refuses "p cnf 10 1\n010 0\n"
#guard refuses "p cnf 10 1\n-010 0\n"
#guard refuses "p cnf 10 1\n1_0 0\n"
#guard refuses "p cnf 10 1\n0x1 0\n"
#guard refuses "p cnf 10 1\n1.0 0\n"
#guard refuses "p cnf 10 1\n+1 0\n"
#guard refuses "p cnf 10 1\n--1 0\n"
#guard refuses "p cnf 10 1\n- 1 0\n"
#guard refuses "p cnf 10 1\n1- 0\n"
#guard refuses "p cnf 10 1\n1 -0\n"
#guard refuses "p cnf 10 1\n1 00\n"
#guard refuses "p cnf 10 1\n1 x 0\n"
#guard refuses "p cnf 10 1\n\u0661 0\n"
#guard refuses "p cnf 4294967298 1\n4294967298 0\n"
#guard refuses "p cnf 2147483648 1\n-2147483648 0\n"

/-! ### One clause on one line -/

#guard refuses "p cnf 1 2\n1 0 -1 0\n"
#guard refuses "p cnf 2 1\n1\n2 0\n"
#guard refuses "p cnf 2 1\n1 2\n"
#guard refuses "p cnf 2 1\n1 2 0 c a comment\n"
#guard refuses "p cnf 1 1\n1 0\n%\n0\n"

/-! ### Characters: nothing that ends a line for one program only -/

#guard refuses "p cnf 2 2\n1 0\nc hi\r2 0\n-1 0\n"
#guard refuses "p cnf 1 1\r1 0\r"
#guard refuses "p cnf 1 1\n1 0\r"
#guard refuses "p cnf 1 1\n1 0\r\r\n"
#guard refuses "p cnf 1 1\n1\r0\n"
#guard refuses "p cnf 1 1\nc hi\x0c-1 0\n1 0\n"
#guard refuses "p cnf 1 1\nc hi\x0b-1 0\n1 0\n"
#guard refuses "p cnf 1 1\nc hi\x1e-1 0\n1 0\n"
#guard refuses "p cnf 1 1\nc hi\u0085-1 0\n1 0\n"
#guard refuses "p cnf 1 1\nc hi\u2028-1 0\n1 0\n"
#guard refuses "p cnf 1 1\nc hi\x1a\n1 0\n"
#guard refuses "p cnf 1 1\nc hi\x00\n1 0\n"
#guard refuses "p cnf 1 1\nc caf\u00e9\n1 0\n"
#guard refuses "p cnf 1 1\n1\x0c0\n"
#guard refuses "p cnf 1 1\n1\u00a00\n"
#guard refuses "\ufeffp cnf 1 1\n1 0\n"

/-! ### Proofs -/

#guard readsProof "1 -2 0\nd 1 2 0\n0\n" [.add [pos 1, neg 2], .del [pos 1, pos 2], .add []]
#guard readsProof "1 0\r\n0\r\n" [.add [pos 1], .add []]
#guard readsProof "\n   1  0 \n d  1  0\n  \n   0 \n" [.add [pos 1], .del [pos 1], .add []]
#guard readsProof "" []
#guard refusesProof "1 0 1 0\n"
#guard refusesProof "1\n0\n"
#guard refusesProof "1 2\n"
#guard refusesProof "d1 0\n"
#guard refusesProof "D 1 0\n"
#guard refusesProof "d d 1 0\n"
#guard refusesProof "1 d 0\n"
#guard refusesProof "010 0\n"
#guard refusesProof "1_0 0\n"
#guard refusesProof "+1 0\n"
#guard refusesProof "-0\n"
#guard refusesProof "4294967298 0\n"
#guard refusesProof "1 0\r0\n"
-- `drat-trim` reads the literals of the next line as the clause to delete.
#guard refusesProof "d 0\n1 2 0\n"
-- For `drat-trim` a file with a letter or a tab near its start is a binary proof.
#guard refusesProof "c (made by hand)\n0\n"
#guard refusesProof "1\t0\n"
-- A proof that stops inside a line was cut off.
#guard refusesProof "0"
#guard refusesProof "1 0\n0"

/-! ### The reason names the line and what is wrong with it -/

#guard says (parseCnf "1 0\np cnf 1 2\n-1 0\n")
  "line 1: a clause in front of the header 'p cnf <variables> <clauses>'"
#guard says (parseCnf "c was cnf 1 1\np cnf 1 2\n1 0\n-1 0\n")
  "line 1: a comment that can be taken for the header, 'cnf' and a number"
#guard says (parseCnf "p cnf 10 1\n010 0\n") "line 2: not a literal: 010"
#guard says (parseCnf "p cnf 1 1\nc hi\r1 0\n1 0\n")
  "line 2: a carriage return with no line feed behind it"
#guard says (parseCnf "p cnf 1 1\nc hi\x0c1 0\n1 0\n")
  "line 2: the character with code 12, and only printable ASCII may stand in a line"
#guard says (parseCnf "p cnf 1 2\n1 0 -1 0\n") "line 2: -1 after the 0 that ends the clause"
#guard says (parseCnf "p cnf 2 1\n1\n2 0\n") "line 2: the 0 that ends a clause is not on its line"
#guard says (parseCnf "p cnf 1 1\n2 0\n") "line 2: variable 2, and the header declares 1"
#guard says (parseCnf "p cnf 2 1\n1 2 0\n0\n")
  "the header declares 1 clauses and the file holds 2"
#guard says (parseCnf "p cnf 1 1\n1 0\n%\n0\n")
  "line 3: a '%'. Old SATLIB files end with a line '%' and a line '0': take both away"
#guard says (parseDrat "1 0\nd 0\n") "line 2: a deletion of the empty clause"
#guard says (parseDrat "1 0\n0") "the last line has no line end, so the proof may have been cut off"

end Ratified.Parse
