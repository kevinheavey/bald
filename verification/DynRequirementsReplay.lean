import DynImportsMir
import DynEncodeMir

/-! Exact output of the import probe for a hidden index, a reused name, an
additional requirement in the same provider and one permanent requirement. -/
open Relr.Dynamic Incremental

private def expected : Option (List Nat) := do
  let raw := 32773
  let next := Mir.scan Mir.start raw
  let (i, j, first) ← Mir.allocate next
  let (k, after, second) ← Mir.allocate j
  let flags := fun old seen strong =>
    (Mir.flags (BitVec.ofNat 16 old) (Mir.bare seen) strong).toNat
  guard (Mir.keep true (Mir.bare true) && Mir.keep false (Mir.bare false))
  let (bytes, count) := Encode.Mir.encode [
      ⟨1, [⟨0x11223344, flags 132 true false, raw, 5⟩, ⟨66, flags first true true, i, 32⟩]⟩,
      ⟨19, [⟨67, flags second false false, k, 34⟩]⟩]
  return [Mir.start, next, Mir.reuse raw, next, i, j, k, after, count] ++ bytes ++
    [flags 3 true true, (Mir.allocate 32767).isNone.toNat, 65536 % 2^32]

def main : IO Unit := do
  let some row := expected | throw (IO.userError "invalid requirements fixture")
  IO.println (String.intercalate " " (row.map toString))
