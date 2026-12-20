import RelrColdRead
import RelrReaderSpec

/-! Relate bounded machine words to the shared byte-level contract. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Reader
open decode

def file (s : Slice Std.U8) : ReaderSpec.File := fun i => (s.val[i]?.map UScalar.val).getD 0

theorem readBytes (s : Slice Std.U8) (p n : Nat) (room : p + n ≤ s.val.length) :
    ((s.val.drop p).take n).map UScalar.val = ReaderSpec.read (file s) p n := by
  have len : n ≤ s.val.length - p := by omega
  apply List.ext_getElem (by simp [ReaderSpec.read, len])
  intro i _ hi
  simp [ReaderSpec.read] at hi
  simp [ReaderSpec.read, file, List.getElem?_eq_getElem (show p + i < s.val.length by omega)]

theorem fieldEq (s : Slice Std.U8) (p n : Nat) (room : p + n ≤ s.val.length) :
    field s p n = ReaderSpec.field (file s) p n := by
  rw [field, readBytes _ _ _ room]
  rfl

private theorem valueBound (xs : List Std.U8) :
    value (xs.map UScalar.val) < 256 ^ xs.length := by
  induction xs with
  | nil => simp [value]
  | cons a xs ih =>
    have ha : a.val < 256 := UScalar.hmax a
    rw [List.map_cons, value, List.length_cons, Nat.pow_succ]
    omega

theorem fieldBound (s : Slice Std.U8) (p n : Nat) : field s p n < 256^n := by
  have h := valueBound ((s.val.drop p).take n)
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

def project (s : Segment) : Mapping.Segment :=
  ⟨s.kind.val, s.offset.val, s.vaddr.val, s.filesz.val, s.memsz.val⟩

theorem word64 (s : Slice Std.U8) (p : Nat) :
    (scalar (field s p 8) : Std.U64).val = field s p 8 := by
  change (BitVec.ofNat 64 (field s p 8)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show field s p 8 < 2^64 from fieldBound s p 8)]

private theorem word32 (s : Slice Std.U8) (p : Nat) :
    (scalar (field s p 4) : Std.U32).val = field s p 4 := by
  change (BitVec.ofNat 32 (field s p 4)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show field s p 4 < 2^32 from fieldBound s p 4)]

theorem programEq (s : Slice Std.U8) (ph : HeaderRoom s) :
    (programs s).map project = ReaderSpec.headers (file s) := by
  obtain ⟨size, fit⟩ := ph
  unfold programs ReaderSpec.headers
  rw [← fieldEq s 56 2 (by omega), ← fieldEq s 32 8 (by omega),
    List.range_eq_range', List.map_map]
  apply List.map_congr_left
  intro i hi
  simp [List.mem_range'] at hi
  let p := phoff s + i * 56
  have room : p + 56 ≤ s.val.length := by unfold phnum at *; unfold p; omega
  change project (segment s p) = ReaderSpec.segment (file s) p
  simp only [segment, project, word32, word64, ReaderSpec.segment]
  rw [fieldEq _ p 4 (by omega), fieldEq _ (p+8) 8 (by omega), fieldEq _ (p+16) 8 (by omega),
    fieldEq _ (p+32) 8 (by omega), fieldEq _ (p+40) 8 (by omega)]

theorem coversEq (addr : Std.U64) (s : Segment) :
    Mapping.hit addr.val (project s) = covers addr s := by
  have sat : (core.num.U64.saturating_add s.vaddr s.filesz).val =
      min (s.vaddr.val + s.filesz.val) Mapping.limit := by
    change (BitVec.ofNat 64 (min (UScalar.max .U64) (s.vaddr.val + s.filesz.val))).toNat = _
    rw [UScalar.max_def, BitVec.toNat_ofNat, Nat.min_comm]
    change min _ Mapping.limit % (2^64) = _
    rw [Nat.mod_eq_of_lt (by unfold Mapping.limit; omega)]
  have kind : s.kind.val = 1 ↔ s.kind = 1#u32 := by scalar_tac
  unfold Mapping.hit covers
  simp only [project, kind, ← sat]
  split_ifs <;> simp_all

theorem mapAtEq (ss : List Segment) (addr : Std.U64)
    (fits : OffsetRoom ss addr) :
    Mapping.offsetOf (ss.map project) addr.val =
      (ss.find? (covers addr)).map fun x => x.offset.val + (addr.val - x.vaddr.val) := by
  have pred : Mapping.hit addr.val ∘ project = covers addr := funext (coversEq addr)
  rw [Mapping.offsetOf, List.find?_map, pred]
  cases h : ss.find? (covers addr) with
  | none => rfl
  | some x =>
    have bound := fits x h
    simp only [Option.map_some, Mapping.translate, project]
    rw [Nat.mod_eq_of_lt (by unfold Mapping.limit; omega)]

theorem mapEq (ss : List Segment) (addr : Std.U64)
    (fits : ∀ x ∈ ss, x.kind = 1#u32 → x.offset.val + x.filesz.val ≤ 2^64) :
    Mapping.offsetOf (ss.map project) addr.val =
      (ss.find? (covers addr)).map fun x => x.offset.val + (addr.val - x.vaddr.val) := by
  exact mapAtEq ss addr (roomOfBounds ss addr fits)

end Relr.Extracted.Reader
