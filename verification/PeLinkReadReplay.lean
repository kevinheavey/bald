import PeLinkReadArchive

/-! Print what the reader finds in each file, for comparison with
`llvm-readobj` by `pe_link_read.py`. -/
open PeLink CoreLink

/-- Adler-32, standing in for contents that would take long to print. -/
def digest (b : ByteArray) : Nat :=
  let (x,y) := b.foldl (fun (x,y) c =>
    let x := (x+c.toUInt32) % 65521
    (x,(y+x) % 65521)) ((1,0) : UInt32 × UInt32)
  y.toNat*65536+x.toNat

def machineName : Machine → String
  | .i386 => "i386" | .x64 => "x64" | .arm64 => "arm64"

def orDash (f : α → String) : Option α → String
  | none => "-"
  | some a => f a

def selectionName : Selection → String
  | .noDuplicates => "1" | .any => "2" | .sameSize => "3" | .exactMatch => "4"
  | .associative i => s!"5:{i}" | .largest => "6" | .newest => "7"

def locationName : Location → String
  | .undefined => "undefined" | .absolute => "absolute" | .common => "common" | .debug => "debug"
  | .inside i => toString i

def printObject (out : IO.FS.Stream) (o : ObjectFile) : IO Unit := do
  out.putStrLn s!"O {orDash machineName o.machine} {o.features}"
  for s in o.sections do
    let comdat := orDash (fun c =>
      s!"{selectionName c.selection},{orDash toString c.leader},{c.checksum}") s.comdat
    out.putStrLn s!"S {s.flags} {orDash toString s.align} {s.size} {s.data.size} {digest s.data} {comdat} {s.name}"
    for f in s.fixups do
      out.putStrLn s!"R {f.offset} {f.kind} {f.target} {f.addend}"
  for s in o.symbols do
    let weak := orDash (fun w => s!"{w.fallback},{w.search}") s.weak
    out.putStrLn s!"Y {locationName s.location} {s.value} {s.storage} {s.function} {weak} {s.name}"
  for d in o.directives do
    out.putStrLn s!"D {d.toList.map Char.toNat}"

def printImport (out : IO.FS.Stream) (i : ImportFile) : IO Unit := do
  let kind := match i.kind with | .code => "code" | .data => "data" | .const => "const"
  let source := match i.source with
    | .ordinal n => s!"ordinal {n}"
    | .named name hint => s!"named {hint} {name}"
  out.putStrLn s!"I {machineName i.machine} {kind} {i.library} {i.symbol} {source}"

partial def print (out : IO.FS.Stream) : Input → IO Unit
  | .object o => do out.putStrLn s!"F {o.path}"; printObject out o
  | .import i => do out.putStrLn s!"F {i.path}"; printImport out i
  | .archive _ members _ => members.forM (print out)
  | .other path reason => out.putStrLn s!"F {path}\nX {reason}"

def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  let mut code := 0
  for path in args do
    match readInput path (← IO.FS.readBinFile path) with
    | .ok input => print out input
    | .error e => IO.eprintln e; code := 1
  return code
