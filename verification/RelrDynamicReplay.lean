import RelrDynamicElf

open Relr Relr.Dynamic

private def dataName := "bald_dyn_data".toUTF8.data.toList.map UInt8.toNat
private def callName := "bald_dyn_call".toUTF8.data.toList.map UInt8.toNat

private def ensure (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

def main (args : List String) : IO Unit := do
  let path :: p :: q :: rest := args | throw (IO.userError "missing DSO")
  let some [slots,got,jump,bx,x,f,by2,y,g,bias,a,b,c,d,e] := rest.mapM String.toNat?
    | throw (IO.userError "invalid dynamic observations")
  let bytes ← IO.FS.readBinFile path
  let first ← IO.FS.readBinFile p
  let second ← IO.FS.readBinFile q
  let providers := [(first,bx),(second,by2)]
  for (file,base,data,func) in [(first,bx,x,f),(second,by2,y,g)] do
    let defs ← IO.ofExcept (exports file base)
    ensure (defs.lookup dataName == some data && defs.lookup callName == some func)
      "provider addresses differ from dlsym"
  let scope ← IO.ofExcept (searchScope providers)
  -- Offsets and addends from the assembly, independent of the dynamic rows.
  let manifest : List Op := [
    ⟨got,.glob dataName⟩, ⟨jump,.jump callName⟩, ⟨slots,.relr (slots+25)⟩,
    ⟨slots+8,.absolute dataName (2^64-7)⟩, ⟨slots+17,.relative (slots+28)⟩]
  let image ← IO.ofExcept (Dynamic.parse bytes)
  ensure (approve bytes providers manifest) "failed dynamic certificate"
  let broken ← IO.FS.readBinFile (p ++ ".bad")
  ensure (!(approve bytes [(broken,bx),(second,by2)] manifest)) "accepted broken SysV hash"
  for ops in [image.ops, image.ops.reverse] do
    let mem := ops.foldl (step scope bias) image.memory
    ensure (manifest.map (fun op => Elf.peek 8 mem op.site) == [a,b,c,d,e])
      "dynamic words differ from the system loader"
  ensure (!(certify bytes [(dataName,x)] manifest)) "accepted missing function"
  ensure (!(certify bytes [(callName,f)] manifest)) "accepted missing data"
  ensure (!(certify bytes scope manifest.tail)) "accepted extra relocation"
  let duplicate := Op.mk 8 (.glob dataName)
  for p in [8,9,15] do
    let xs := [duplicate, Op.mk p (.jump callName)]
    ensure (!(Dynamic.check scope image.memory xs xs)) "accepted overlapping operations"
  for mutation in ["implicit","explicit","symbol","kind","count","index","packed"] do
    let bad ← IO.FS.readBinFile (path ++ "." ++ mutation)
    ensure (!(certify bad scope manifest)) s!"accepted corruption: {mutation}"
