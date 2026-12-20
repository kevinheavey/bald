import IndexedList
import DynDirectory
import DynHash

open Relr Relr.Dynamic

/-- The generated exports have distinct names and identical GNU hashes.
The malformed file keeps the same symbol extent and loses a chain row. -/
private def probe (path : System.FilePath) (expected defined : Nat) (valid : Bool) : IO Unit := do
  let b ← IO.FS.readBinFile path
  let d ← IO.ofExcept (readDir b)
  let n ← IO.ofExcept (hashCount b d.ss d.ts)
  unless n == expected do throw (IO.userError s!"{path}: count {n}, expected {expected}")
  let syms ← IO.ofExcept (readSymbols b d n)
  let names := syms.map DynSym.name
  let exports := (syms.indexed.filter fun e => e.2.shndx != 0).map Prod.fst
  unless exports.length == defined do
    throw (IO.userError s!"{path}: unexpected export count")
  unless checkHashes b d.ss d.ts names exports == valid do
    throw (IO.userError s!"{path}: unexpected validation result")
  if valid then
    let (_,tables) ← IO.ofExcept (HashIndex.decode b d.ss d.ts)
    for i in exports do
      for t in tables do
        unless t.candidates names exports (names.getD i []) == [i] do
          throw (IO.userError s!"{path}: missing or ambiguous row {i}")

def main (args : List String) : IO Unit := do
  for dir in args do
    let root : System.FilePath := dir
    probe (root / "imports.so") 4 0 true
    for style in ["gnu","sysv","both","extended","stripped-sysv","stripped-both"] do
      probe (root / (style ++ ".so")) 33 32 true
    probe (root / "truncated.so") 33 32 false
    let b ← IO.FS.readBinFile (root / "stripped-gnu.so")
    let d ← IO.ofExcept (readDir b)
    match hashCount b d.ss d.ts with
    | .error "sectionless image needs DT_HASH" => pure ()
    | _ => throw (IO.userError "expected a missing independent count")
