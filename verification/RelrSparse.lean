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

private theorem donate_exact {read : Nat → Option α} {dest src : List Nat} {rs : List α}
    (reads : src.map read = rs.map some) (balanced : rs.length = dest.length) :
    Mir.donate read dest src = some (dest.zip rs) := by
  induction dest generalizing src rs with
  | nil => simp [Mir.donate]
  | cons d ds ih =>
    cases rs with
    | nil => simp at balanced
    | cons r rs =>
      cases src with
      | nil => simp at reads
      | cons s ss =>
        simp only [List.map_cons, List.cons.injEq] at reads
        rw [Mir.donate, reads.1, ih reads.2 (Nat.succ.inj balanced)]
        rfl

private theorem zip_limit (a : List Nat) (b : List α) :
    let k := min a.length b.length
    a.zip b = (a.take k).zip (b.take k) := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys =>
      simp only [List.length_cons, show min (xs.length+1) (ys.length+1) = min xs.length ys.length + 1 by omega, List.zip_cons_cons, List.take_succ_cons]
      rw [← ih]

/-- The enumerate extension and the donation loop never both emit.
This is independent of saturation at the old end of the table. -/
private theorem join (hs : List Nat) (m : Nat) (incoming supply : List α) (filled : Nat)
    (openSlots : filled ≤ hs.length) (arrived : filled ≤ incoming.length)
    (needed : supply.length = hs.length - filled)
    (one : filled = hs.length ∨ filled = incoming.length) :
    (hs.take filled).zip (incoming.take filled) ++ (incoming.drop filled).enumFrom m ++
      (hs.drop filled).zip supply =
    (hs ++ List.range' m (incoming.length - filled)).zip (incoming ++ supply) := by
  have eq : (hs.take filled).length = (incoming.take filled).length := by
    simp [List.length_take, Nat.min_eq_left openSlots, Nat.min_eq_left arrived]
  have decomp : hs ++ List.range' m (incoming.length - filled) =
      hs.take filled ++ (hs.drop filled ++ List.range' m (incoming.length - filled)) := by
    rw [← List.append_assoc, List.take_append_drop]
  have incomingEq : incoming ++ supply = incoming.take filled ++ (incoming.drop filled ++ supply) := by
    rw [← List.append_assoc, List.take_append_drop]
  rw [decomp, incomingEq, List.zip_append eq, List.append_assoc]
  rcases one with a | a
  · have empty : supply = [] := by cases supply <;> first | rfl | simp at needed; omega
    simp [empty, a, List.enumFrom_eq_zip_range', List.length_drop]
  · simp [a]

variable (gone : α → Bool)

private theorem difference (m h c : Nat) (ok : h ≤ m) :
    m - h + c - m = c - min h c := by omega

theorem fill_exact (old coming : List α) :
    Mir.fill gone old coming = some (split gone old coming, sparse gone old coming) := by
  let hs := holes gone 0 old
  let live := holes gone 0 (front gone old coming)
  let k := min hs.length coming.length
  let n := split gone old coming
  have balance := hole_balance gone old coming
  have eq : n = old.length - hs.length + coming.length := balance.1
  have fit : k ≤ live.length := balance.2.2.1
  have amt : (donors gone old coming).length = live.length - k := balance.2.2.2
  have more : k ≤ coming.length := Nat.min_le_right _ _
  have count : n - old.length = coming.length - k := by
    rw [eq]
    exact difference _ _ _ (by
      have h := holes_length gone old 0
      exact Nat.le.intro h)
  have one : k = live.length ∨ k = coming.length := by
    by_cases lt : n ≤ old.length
    · right
      exact Nat.le_antisymm more (Nat.le_of_sub_eq_zero (count.symm.trans (Nat.sub_eq_zero_of_le lt)))
    · have same : live = hs := by
        change holes gone 0 (old.take n) = hs
        rw [List.take_of_length_le (Nat.le_of_not_ge lt)]
      left
      rw [same]
      exact Nat.min_eq_left (by rw [eq] at lt; omega)
  obtain ⟨first,rest⟩ := remaining gone old n k fit
  have donor := donate_exact (dest := live.drop k) (rs := donors gone old coming)
    (reverse_reads gone old n) (by rw [List.length_drop, amt])
  dsimp only [Mir.fill]
  rw [indices, ← show n = old.length - (holes gone 0 old).length + coming.length from eq, rest]
  change Mir.donate _ ((holes gone 0 (old.take n)).drop k) _ = _ at donor
  rw [donor]
  simp only [Option.bind_eq_bind, Option.some_bind, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
  rw [(sparse_exact gone old coming).1, count, zip_limit hs coming, first]
  exact ⟨trivial, join live old.length coming (donors gone old coming) k fit more amt one⟩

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
    (List.length_append _ _).symm.trans (List.filter_append_perm relative new).length_eq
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
  simp only [Option.bind_eq_bind, Option.some_bind, Option.pure_def,
    Nat.mul_comm _ 24, rewrite, patches, address, raw, survivors]

/-- A late refusal can leave writes staged. Truncation at the saved
checkpoint restores the exact prior queue, independently of the payload. -/
theorem rollback (offset capacity : Nat) (old other new : List α) (prior : List Write)
    (short : capacity < 24 * (split gone old (new.filter relative) +
      (survivors gone other ++ new.filter (fun r => !relative r)).length)) :
    ∃ v, Mir.stage gone relative wire offset capacity old other new = some v ∧
      v.used = none ∧ (prior ++ v.writes).take prior.length = prior := by
  refine ⟨_, stage_exact _ _ _ _ _ _ _ _, ?_, List.take_left _ _⟩
  exact if_neg (Nat.not_le_of_lt short)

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
    rw [len, if_pos fit, n]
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
  have no : (incoming e).filter (fun _ => false) = [] := List.filter_eq_nil.mpr (by simp)
  simp [changes, yes, no, len, fit, rewrite, survivors, raw, putAll]

end Relr.Sparse
