/-
Print how the readers read every file of a directory, for `tools/readers.py`.

    lake env lean --run tools/Reading.lean <directory>

One line for each `.cnf` and `.drat` file, tabs in between: its name, `read` or
`refused`, and then the clauses or steps, or the reason.
-/
import Ratified.Parse

open Ratified

def showClause (c : Clause) : String :=
  String.join (c.map fun l => (if l.pol then "" else "-") ++ toString l.var ++ " ") ++ "0"

def showStep : Step → String
  | .add c => "a " ++ showClause c
  | .del c => "d " ++ showClause c

def reading (path : System.FilePath) : IO (Except String String) := do
  try
    let text ← IO.FS.readFile path
    if path.extension == some "cnf" then
      return (Parse.parseCnf text).map fun f => " ".intercalate (f.map showClause)
    else
      return (Parse.parseDrat text).map fun s => " ".intercalate (s.map showStep)
  catch e => return .error (toString e)

def main (args : List String) : IO UInt32 := do
  for directory in args do
    for entry in ← System.FilePath.readDir directory do
      if entry.path.extension == some "cnf" || entry.path.extension == some "drat" then
        match ← reading entry.path with
        | .ok found => IO.println s!"{entry.fileName}\tread\t{found}"
        | .error why => IO.println s!"{entry.fileName}\trefused\t{why.replace "\n" " "}"
  return 0
