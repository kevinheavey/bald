import IndexedList
import RelrSparseMir
import RelrSparseIndices
import RelrDualInPlace

/-!
Match the independent front/survivor model with the iterator program
from the compiler. The equality is on the entire ordered write queue.
-/
namespace Relr.Sparse

open Dual Dual.Compact Store FileHistory

theorem admitted (tags area : Nat × Nat) (count n : Nat) :
    Mir.admitted tags area count n ↔ tags = area ∧ n ≤ count ∧ count ≤ n + 4096 := by
  simp [Mir.admitted, and_assoc, Nat.sub_le_iff_le_add, Nat.add_comm n]

variable {α : Type}

variable (gone : α → Bool)

theorem fill_exact (old coming : List α) :
    Mir.fill gone old coming = some (split gone old coming, sparse gone old coming) := by
  have h := transfer_exact gone old coming
  simp only [transfer, Option.bind_eq_bind] at h
  dsimp only [Mir.fill]
  rw [indices, ← (hole_balance gone old coming).1, List.indexedFrom_eq_zip_range', List.length_drop]
  generalize e : donate _ _ _ = out at h ⊢
  cases out <;> simp_all

variable (relative : α → Bool) (wire : α → List Nat)

/-- Bound every size and index touched by the extracted arithmetic.
The envelope covers even a rejected growth probe, whose tentative
addresses can extend beyond the reserved capacity. -/
theorem arithmetic (old other new : List α) (offset : Nat)
    (vector : 24 * (old.length + other.length + new.length) < 2^63)
    (space : offset + 24 * (old.length + other.length + new.length) < 2^64) :
    let coming := new.filter relative
    let tail := survivors gone other ++ new.filter (fun r => !relative r)
    let hs := holes gone 0 old
    let filled := min hs.length coming.length
    let n := old.length - hs.length + coming.length
    hs.length ≤ old.length ∧ filled ≤ hs.length ∧ filled ≤ coming.length ∧
    24 * (n + tail.length) < 2^63 ∧ offset + n * 24 < 2^64 ∧
    (∀ i, i < (coming.drop filled).length → old.length + i < n) ∧
    (∀ i, i < old.length + other.length → 24 * i + 24 < 2^63) ∧
    ∀ out, Mir.fill gone old coming = some (n,out) →
      ∀ p ∈ out, p.1 < n ∧ offset + p.1 * 24 + 24 < 2^64 := by
  let coming := new.filter relative
  let hs := holes gone 0 old
  let n := split gone old coming
  have h : hs.length ≤ old.length := Nat.le.intro (holes_length gone old 0)
  have bound : (survivors gone other).length ≤ other.length := List.length_filter_le _ _
  have total : coming.length + (new.filter (fun r => !relative r)).length = new.length :=
    (List.length_append).symm.trans (List.filter_append_perm relative new).length_eq
  have eq : n = old.length - hs.length + coming.length := (hole_balance gone old coming).1
  have addr : offset + n * 24 < 2^64 := by omega
  dsimp only
  rw [← show n = old.length - (holes gone 0 old).length + (new.filter relative).length from eq]
  refine ⟨h, Nat.min_le_left _ _, Nat.min_le_right _ _, ?_, addr, ?_, ?_, ?_⟩
  · rw [List.length_append]
    change 24 * (n + ((survivors gone other).length + _)) < _
    omega
  · intro i hi
    rw [List.length_drop] at hi
    change i < coming.length - min hs.length coming.length at hi
    omega
  · intro i hi; omega
  · intro out exec p hp
    rw [fill_exact] at exec
    have back : out = sparse gone old coming := (congrArg Prod.snd (Option.some.inj exec)).symm
    rw [back, (sparse_exact gone old coming).1] at hp
    obtain ⟨j, r⟩ := p
    have mem := (List.of_mem_zip hp).1
    have lt : j < n := by
      rcases List.mem_append.mp mem with x | x
      · have hi := (bounds gone x).2
        rw [front, List.length_take, Nat.zero_add] at hi
        exact Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
      · rw [List.mem_range'_1] at x
        change old.length ≤ j ∧ j < old.length + (n - old.length) at x
        omega
    exact ⟨lt, show offset + j * 24 + 24 < 2^64 by omega⟩


/-- Every write, the returned split point and the late capacity check. -/
theorem stage_exact (offset capacity : Nat) (old other new : List α) :
    let coming := new.filter relative
    let tail := survivors gone other ++ new.filter (fun r => !relative r)
    let n := split gone old coming
    let bytes := 24 * (n + tail.length)
    Mir.stage gone relative wire offset capacity old other new = some
      ⟨rewrite gone wire offset old coming tail,
        if bytes ≤ capacity then some (bytes,n) else none⟩ := by
  dsimp only [Mir.stage]
  rw [fill_exact]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Nat.mul_comm _ 24, rewrite, patches, address, raw, survivors]
  rfl

/-- A late refusal can leave writes staged. Truncation at the saved
checkpoint restores the exact prior queue, independently of the payload. -/
theorem rollback (offset capacity : Nat) (old other new : List α) (prior : List Write)
    (short : capacity < 24 * (split gone old (new.filter relative) +
      (survivors gone other ++ new.filter (fun r => !relative r)).length)) :
    ∃ v, Mir.stage gone relative wire offset capacity old other new = some v ∧
      v.used = none ∧ (prior ++ v.writes).take prior.length = prior := by
  refine ⟨_, stage_exact _ _ _ _ _ _ _ _, ?_, List.take_left⟩
  exact ite_eq_right (Nat.not_le_of_lt short)

theorem publication (w : ∀ r, (wire r).length = 24)
    (offset capacity size : Nat) (old other new : List α)
    (left : ∀ r ∈ old, relative r) (right : ∀ r ∈ other, ¬relative r)
    (f : File) (prior : holds wire f offset old)
    (space : offset + capacity ≤ size)
    (fit : 24 * (survivors gone (old ++ other) ++ new).length ≤ capacity) :
    let all := survivors gone (old ++ other) ++ new
    ∃ (v : Mir.Staged) (first tail : List α), Mir.stage gone relative wire offset capacity old other new = some v ∧
      v.used = some (24 * all.length, first.length) ∧
      (first ++ tail).Perm all ∧ (∀ r ∈ first, relative r) ∧
      tail = all.filter (fun x => !relative x) ∧
      ∀ s : Schedule v.writes,
        let final := store size f (s.workers ++ serial v.writes s.order)
        final.2 ∧ holds wire final.1 offset (first ++ tail) ∧
          ∀ i, i < offset ∨ offset + 24 * all.length ≤ i → final.1 i = f i := by
  obtain ⟨n, perm, yes, _, same⟩ := Compact.partition gone relative old other new left right
  have len := perm.length_eq
  rw [List.length_append, n] at len
  refine ⟨_,_,_,stage_exact _ _ _ _ _ _ _ _,?_,perm,yes,same.symm,?_⟩
  · dsimp only
    rw [len, ite_eq_left fit, n]
  · intro s
    rw [← len] at fit ⊢
    exact placed gone w old (new.filter relative)
      (survivors gone other ++ new.filter (fun r => !relative r)) offset size f prior (Nat.le_trans (Nat.add_le_add_left fit _) space) s

open InPlace

/-- Specialize to the relative-only checkpoint used by mixed RELR/RELA
histories. A failed staging or capacity check falls back to the full
writer. On success append size and count, leaving the address untouched. -/
def plan (d : Layouts) (e : Edit) (o : Nat) (rows : Rows) : Option (List Write) := do
  let v ← Mir.stage (InPlace.gone e) (fun _ => true) InPlace.wire (d.right.offset e.address)
    e.capacity rows [] (incoming e)
  let (bytes,n) ← v.used
  return v.writes ++ [word 8 false d.right.sizeTag bytes, word 8 false o n]

theorem plan_exact (d : Layouts) (e : Edit) (o : Nat) (rows : Rows)
    (fit : 24 * (e.next rows).length ≤ e.capacity) :
    plan d e o rows = some (changes d e o rows) := by
  have len : (packedOrder e rows).length = split (InPlace.gone e) rows (incoming e) :=
    (sparse_exact (InPlace.gone e) rows (incoming e)).2.2.2
  rw [← (order_perm e rows).length_eq, len] at fit
  rw [plan, stage_exact]
  have yes : (incoming e).filter (fun _ => true) = incoming e := List.filter_eq_self.mpr (by simp)
  have no : (incoming e).filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
  simp [changes, yes, no, len, fit, rewrite, survivors, raw, putAll]

end Relr.Sparse
