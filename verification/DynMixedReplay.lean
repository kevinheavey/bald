import DynMixedElf
open Relr Relr.Dynamic Relr.Dynamic.Mixed

/-- The live trace supplies the two runtime placements. All other
fields are measured independently and must match the prediction. -/
private def predict (r : Run) (policy : Policy) : List Nat :=
  let p := r.plan
  let oracle := fun _ _ => r.returned
  let initial := before p policy oracle
  let (a,ctor) := invoke p policy initial oracle
  let (b,main) := invoke p policy ctor oracle
  let addr := Tls.ie p.block.tp (Elf.peek 8 main.mem p.tls)
  let tls := Tls.initialMemory (fun _ => 0) [p.block]
  let result := fun v => if v == some r.returned then r.result else 0
  [p.dst,p.size,Elf.peek 8 main.mem p.dst,Elf.peek 8 main.mem (p.dst+8),
   p.block.tp,addr,Elf.peek 8 tls addr,r.bias,r.returned,r.init,r.fini,p.slot,
   Elf.peek 8 initial.mem p.slot,Elf.peek 8 ctor.mem p.slot,Elf.peek 8 main.mem p.slot,
   result a,result b,1]

private def checkTrace (exe lib data : ByteArray) (mode : Policy) : Except String Unit := do
  if data.size != 144 then throw "wrong trace length"
  let r ← inspect exe lib (Elf.number data 56 8) (Elf.number data 32 8)
  let expected := predict r mode
  let actual := (List.range 18).map fun i => Elf.number data (8*i) 8
  if expected != actual then throw s!"expected {expected}, observed {actual}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected mixed test directory")
  let exe ← IO.FS.readBinFile (dir ++ "/consumer")
  let lib ← IO.FS.readBinFile (dir ++ "/provider.so")
  IO.ofExcept (checkTrace exe lib (← IO.FS.readBinFile (dir ++ "/live")) .lazy)
  for i in List.range 20 do
    let data ← IO.FS.readBinFile (dir ++ s!"/bad-{i}")
    if (checkTrace exe lib data .lazy).toOption.isSome then
      throw (IO.userError s!"accepted control {i}")
    if i ≥ 18 then
      IO.ofExcept (checkTrace exe lib data (if i == 18 then .now else .noCache))
