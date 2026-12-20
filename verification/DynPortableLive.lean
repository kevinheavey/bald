import DynPortable

open Relr Relr.Dynamic Relr.Dynamic.Abi Relr.Dynamic.Portable Relr.Elf Relr.Store

private def chars (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def observe (entry : Image × File) (name : String) (version : Option String)
    (count : Nat) : Except String (List Nat) := do
  let o := entry.1
  let [sym] := o.exports.filter fun s =>
    s.name == chars name && s.versionName == version.map chars
    | throw "missing or duplicate versioned export"
  let t := o.hdr.arch
  return sym.addr :: (List.range count).map fun i =>
    word t entry.2 (sym.addr-o.src.bias+i*t.width)

private def compareLive (root a b leaf : Source) (expected : List Nat) :
    Except String Unit := do
  let graph ← load root [leaf,b,a]
  let [r,x,y,l] := graph | throw "expected a diamond"
  let (left,right) := if x.1.node.soname == chars "a.so" then (x,y) else (y,x)
  let item := fun obj => do
    let old ← observe obj "item" (some "V1") 1
    let cur ← observe obj "item" (some "V2") 2
    pure (old ++ cur)
  let got := (← observe r "slots" none 3) ++ (← item left) ++
    (← item right) ++ (← observe l "leaf" none 1)
  need (got == expected) s!"Lean {got} guest {expected}"

private def source (dir : System.FilePath) (name : String) (bias : Nat) : IO Source := do
  return ⟨← IO.FS.readBinFile (dir / (name ++ ".so")),bias,none⟩

def main (args : List String) : IO Unit := do
  let (root,style,targets,observer) ← match args with
    | [root,style] => pure (root,style,13,"glibc dlopen")
    | [root,style,"guest"] => pure (root,style,8,"freestanding loaders")
    | [root,style,"rtld"] => pure (root,style,5,"glibc startup loaders")
    | _ => throw (IO.userError "expected results directory, hash style and optional guest or rtld mode")
  let path := System.FilePath.mk root
  let records := (← IO.FS.readFile (path / "records")).trimAscii.toString.splitOn "\n"
  let names := records.map (fun r => (r.splitOn " ").head!)
  unless names.length == targets && names.eraseDups.length == targets do
    throw (IO.userError "incomplete or duplicate live target matrix")
  for line in records do
    let name :: _ := line.splitOn " " | throw (IO.userError "missing architecture")
    let dir := path / name
    for order in ["ab","ba"] do
      let live := (← IO.FS.readFile (dir / (order ++ ".live"))).trimAscii.toString.splitOn " "
      let some (r::a::b::l::words) := live.mapM String.toNat?
        | throw (IO.userError "invalid live addresses")
      let check := compareLive (← source dir order r) (← source dir "a" a)
        (← source dir "b" b) (← source dir "leaf" l) words
      if let .error e := check then throw (IO.userError s!"{name}/{order} {e}")
  IO.println s!"Lean and {observer} agree on {2 * targets} {style} DSO graphs across {targets} targets"
