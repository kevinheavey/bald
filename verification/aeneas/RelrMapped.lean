import RelrBounds

/-! Sequential semantics for the mapped writer. The bounds check is the
extracted Rust function. A slice replacement models copy_nonoverlapping. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open Reader Replay

namespace Mapped

def copy (s : Bytes) (w : Store.Write) : Bytes :=
  s.setSlice! w.offset (w.bytes.map (scalar (ty := .U8)))

def execute : Bytes → List Store.Write → Result Bytes
  | s, [] => ok s
  | s, w :: ws => do
    let b ← decode.write_fits s.len (scalar w.offset) (scalar w.bytes.length)
    if b then execute (copy s w) ws else fail .panic

private theorem applyOne (s : Bytes) (w : Store.Write) (f : Store.File)
    (eq : ∀ i (hi : i < s.val.length), s.val[i] = scalar (f i)) :
    ∀ i (hi : i < (copy s w).val.length), (copy s w).val[i] = scalar (Store.applyWrite f w i) := by
  intro i hi
  simp only [copy, Slice.setSlice!, Slice.from_val, List.length_setSlice!] at hi ⊢
  unfold Store.applyWrite
  split
  · by_cases mid : i - w.offset < w.bytes.length
    · rw [List.getElem_setSlice!_middle _ _ _ _ (by simp; omega)]
      simp [mid]
    · rw [List.getElem_setSlice!_same _ _ _ _ (by simp; omega)]
      simp [List.getElem?_eq_none (Nat.le_of_not_lt mid), eq i hi]
  · rw [List.getElem_setSlice!_same _ _ _ _ (by simp; omega)]
    exact eq i hi

private theorem executeAll (s : Bytes) (ws : List Store.Write) (f : Store.File)
    (eq : ∀ i (hi : i < s.val.length), s.val[i] = scalar (f i))
    (small : s.val.length < 2^64)
    (fit : ∀ w ∈ ws, w.offset + w.bytes.length ≤ s.val.length) :
    ∃ out, execute s ws = ok out ∧ out.val.length = s.val.length ∧
      ∀ i (hi : i < out.val.length), out.val[i] = scalar (Store.queue f ws i) := by
  induction ws generalizing s f with
  | nil => exact ⟨s, rfl, rfl, eq⟩
  | cons w ws ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp fit
    have p : (scalar (ty := .U64) w.offset).val = w.offset := by
      change (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have n : (scalar (ty := .Usize) w.bytes.length).val = w.bytes.length := by
      have mx := UScalar.hBounds s.len
      change (BitVec.ofNat _ _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at mx; change _ < 2^System.Platform.numBits; omega)]
    obtain ⟨b, run, yes⟩ := Edit.returned (mappedBounds s.len (scalar w.offset) (scalar w.bytes.length))
    have good : b = true := by simpa [p, n, first] using yes
    have size : (copy s w).val.length = s.val.length := by simp [copy, Slice.setSlice!]
    obtain ⟨out, done, len, same⟩ := ih (copy s w) _ (applyOne s w f eq)
      (by rwa [size]) (by rwa [size])
    exact ⟨out, by simp [execute, run, good, done], len.trans size, same⟩

end Mapped

theorem mappedStore (s : Bytes) (q : Edit.Queue) (small : s.val.length < 2^64)
    (bounds : ∀ w ∈ writes q, w.offset + w.bytes.length ≤ s.val.length) :
    Mapped.execute s (writes q) = ok (save s q) := by
  obtain ⟨out, run, len, same⟩ := Mapped.executeAll s _ (file s)
    (by intro i hi; simp [file, hi, asScalar]) small bounds
  rw [run]
  congr 1
  apply Slice.ext
  apply List.ext_getElem (by simpa)
  intro i hi _
  simp [same i hi, save]

#print axioms mappedStore
end Relr.Extracted
