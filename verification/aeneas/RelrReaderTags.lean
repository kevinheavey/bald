import RelrReaderBytes

/-! Match the dynamic row offsets and values to the shared contract. -/
open Aeneas Aeneas.Std bald_elf_relr
namespace Relr.Extracted.Reader
open decode

private theorem rowCount (s : Slice Std.U8) (p n : Nat) :
    (rows s p n).length ≤ n := by
  induction n generalizing p with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows]
    split
    · simp
    · simpa using ih (p+16)

def pair (x : Std.U64 × Std.U64) := (x.1.val, x.2.val)

private theorem rowLookup (s : Slice Std.U8) (p n : Nat) (key : Std.U64)
    (small : s.val.length + 16 < 2^64) (room : p + n * 16 ≤ s.val.length) :
    ((rows s p n).find? fun x => decide (x.2.tag = key)).map (fun x => (x.1.val, x.2.value.val)) =
      (ReaderSpec.slot (file s) key.val p n).map fun q =>
        (q-8, ReaderSpec.field (file s) q 8) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have pos : (scalar p : Std.U64).val = p := by
      change (BitVec.ofNat 64 p).toNat = p
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have eq : (scalar (field s p 8) : Std.U64) = key ↔ field s p 8 = key.val := by
      constructor
      · intro e
        rw [← e, word64]
      · intro e
        rw [e, asScalar]
    rw [rows, ReaderSpec.slot, ← fieldEq s p 8 (by omega)]
    by_cases z : field s p 8 = 0
    · simp [z]
    by_cases hit : field s p 8 = key.val
    · rw [ite_eq_right z, ite_eq_right z, ite_eq_left hit]
      have h := eq.mpr hit
      simp [h, pos, word64]
      exact fieldEq s (p+8) 8 (by omega)
    · simp [z, eq, hit, ih (p+16) (by omega)]

theorem entryEq (s : Slice Std.U8) (key : Std.U64) (small : s.val.length + 16 < 2^64)
    (ph : HeaderRoom s) (dyn : DirectoryRoom s (programs s)) :
    ((directory s (programs s)).bind fun d => entry d key).map pair =
      ReaderSpec.entry (file s) (ReaderSpec.headers (file s)) key.val := by
  have pred : (fun x : Mapping.Segment => decide (x.kind = 2)) ∘ project =
      (fun x : Segment => decide (x.kind = 2#u32)) := by
    funext x
    simp [project, show x.kind.val = 2 ↔ x.kind = 2#u32 by scalar_tac]
  rw [ReaderSpec.entry, ← programEq s ph, List.find?_map, pred]
  unfold directory firstDynamic
  cases h : (programs s).find? (fun x => decide (x.kind = 2#u32)) with
  | none => rfl
  | some seg =>
    have max := s.property
    have bound := dyn seg h
    have fits : (rows s seg.offset.val (seg.filesz.val / 16)).length ≤ Std.Usize.max :=
      (rowCount _ _ _).trans (by omega)
    simp only [Option.bind_eq_bind, Option.map_some, Option.bind_some, entry, pack, dite_eq_left fits,
      alloc.vec.Vec.from_val, Option.map_map, project]
    have eq := rowLookup s seg.offset.val (seg.filesz.val / 16) key small (by omega)
    simp only [Function.comp_def, pair]
    rw [eq]
    cases ReaderSpec.slot (file s) key.val seg.offset.val (seg.filesz.val / 16) <;> rfl

end Relr.Extracted.Reader
