import BaldElfRelr.Funs

/-! Concrete observations of the same four Rust methods in the baseline
and the isolated RELA translations. No proof imports are needed. -/
open Aeneas Aeneas.Std Result bald_elf_relr decode alloc.vec

-- A nonzero signed addend must survive the little-endian projection.
def X129 : Option Int :=
  match (Rela.from_le ⟨4096#u64, 8#u64, 1#i64⟩).match with
  | .ok r => some r.addend.val
  | _ => none

-- Two writes that differ in the low byte must remain distinguishable.
private def staged (x : Std.I64) : Option (List Nat) :=
  let p : EditPlan := ⟨Vec.new Std.U64, Vec.new Rela, ⟨0#u64, 16#u64⟩⟩
  let w : Writes := ⟨Vec.new (Std.U64 × Vec Std.U8)⟩
  match (p.push (.Packed 32#u64 ⟨4096#u64, 0#u32, 8#u32, x⟩) w).match with
  | .ok (_, v) => v.bytes.val.head?.map fun entry => entry.2.val.map UScalar.val
  | _ => none

def X79 := staged 256#i64
def X130 := staged 1#i64

-- A symbolic relocation at the same address must remain residual.
def X131 : Option Bool :=
  match (packable ⟨4096#u64, 1#u32, 8#u32, 1#i64⟩ 8#u32).match with
  | .ok choice => some choice
  | _ => none

-- Exact capacity must permit publication.
def X132 : Option Bool :=
  let area : Area := ⟨4096#u64, 32#u64, 0#u64, 8#u64⟩
  match (area.with_used 8#u64).match with
  | .ok room => some room.isSome
  | _ => none
