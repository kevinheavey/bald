import DynWriter

open Relr.Dynamic.Writer

private def expected (n : Nat) : List Nat :=
  let xs := ([0,1,2,0x8003,0x7fff,0xffff] : List Nat).take (n+1)
  let ns : List VerNeed := (List.range n).map fun i =>
    ⟨0x01020304+i, (List.range (i+1)).map fun j =>
      ⟨0x10203040+i, j%2*2, 0x1122+j, 0xfedcba98-j⟩⟩
  let ds : List VerDef := (List.range n).map fun i =>
    ⟨i+1, if i == 0 then 1 else 0, 0x3456789a+i, 0xaabbccdd+i,
      (List.range i).map fun j => 0x01234567+j⟩
  let pad := fun k => List.replicate k 0xa5
  pad 3 ++ symbols xs ++ pad 5 ++ needs ns ++ pad 7 ++ defs ds ++ pad 11

def main : IO Unit := do
  for n in [:6] do
    IO.println s!"dyn-writer {n} {expected n}"
