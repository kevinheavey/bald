import DynGroup

open Relr Relr.Dynamic

private def num (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "invalid number")
  return n

private def loadCase (dir : String) : IO (Source × Source) := do
  let live : System.FilePath := dir ++ "/live"
  let data ← if ← live.pathExists then
      (← IO.FS.readFile live).trimAscii.toString.splitOn " " |>.mapM num
    else pure [0x20000000,0x40000000]
  let a :: b :: expected := data | throw (IO.userError "missing load biases")
  if (← live.pathExists) && expected.length != 5 then throw (IO.userError "incomplete live observation")
  let root : Source := ⟨← IO.FS.readBinFile (dir ++ "/main"),a,some [1]⟩
  let lib : Source := ⟨← IO.FS.readBinFile (dir ++ "/libv.so"),b,none⟩
  let p ← IO.ofExcept (verify root [lib])
  let [o,d] := p.objects | throw (IO.userError "missing library")
  let [old] := d.symbols.filter (fun x => x.name == [105,116,101,109] && x.versionName == some [86,49])
    | throw (IO.userError "missing V1")
  let [current] := d.symbols.filter (fun x => x.name == [105,116,101,109] && x.versionName == some [86,50])
    | throw (IO.userError "missing V2")
  let [req] := o.rs.filter (fun r => (r.expr.ref.bind Symbol.versionName) == some [86,49])
    | throw (IO.userError "missing V1 site")
  let words := (List.range 4).map fun i => Elf.peek 8 (p.loaded o) (req.site + i*8)
  let [x,y,z,w] := words | throw (IO.userError "length")
  unless x == old.addr && y == current.addr && z ≥ a && z < a + o.src.bytes.size &&
      w == current.addr + 8 && x != y && o.rs.any (fun r => match r.expr with
        | .jump _ => true | _ => false) do
    throw (IO.userError s!"{dir} unexpected result {words}")
  unless expected.isEmpty || expected == req.site :: words do
    throw (IO.userError s!"{dir} expected {expected}, got {req.site :: words}")
  return (root,lib)

def main (args : List String) : IO Unit := do
  let cases ← args.mapM loadCase
  unless (cases.map (fun c => c.1.machine)).mergeSort (· ≤ ·) == [21,183,243,258] do
    throw (IO.userError "incomplete architecture coverage")
  for (r,_) in cases do
    for (_,l) in cases do
      if r.machine != l.machine then
        let .error "incompatible library architecture or type" := verify r [l]
          | throw (IO.userError "wrong cross-ABI rejection")
