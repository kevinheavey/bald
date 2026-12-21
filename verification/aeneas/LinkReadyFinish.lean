import LinkReadyWalk

/-! At the end of resolution Rust exposes the prefix selected by
the initialized count. Check each exposed slot, and prove the
prefix is the whole region for a covering walk. -/
open Aeneas Aeneas.Std Result KeyNumbers.bald_resolve_shard_state
namespace LinkReference.Ready
set_option maxHeartbeats 3300000

variable {α β : Type}

private def assumeReady (slot : Option α) : Result α :=
  match slot with
  | some x => ok x
  | none => fail .panic

def expose (s : Region α) : Result (List α) := do
  let count ← InitializedGlobals.impl.count s.ready
  if count.val ≤ s.slots.length then
    (s.slots.take count.val).mapM assumeReady
  else fail .arrayOutOfBounds

variable {size : Std.Usize} {owner : Nat → α} {s : Region α} {seen : List Nat}
    {index : β → Std.U32} {init : β → Result α} {xs : List β}

private theorem unwrap (ys : List α) :
    (ys.map some).mapM assumeReady = ok ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,List.mapM_cons,assumeReady,bind_tc_ok,ih,bind_tc_ok]
    rfl

theorem Occupied.expose (h : Occupied size owner seen s) (all : ∀ i < size.val, i ∈ seen) :
    s.ready.count.val = size.val ∧ s.slots = ((List.range size.val).map owner).map some ∧
    Ready.expose s = ok ((List.range size.val).map owner) := by
  have count := h.tracks.full.2.mpr all
  have full : s.slots = ((List.range size.val).map owner).map some := by
    apply List.ext_getElem?
    intro i
    by_cases inside : i < size.val
    · rw [h.atSlot _ inside,ite_eq_left (all i inside)]
      simp [inside]
    · rw [List.getElem?_eq_none (by rw [h.length]; omega),List.getElem?_eq_none (by simp; omega)]
  refine ⟨count,full,?_⟩
  rw [Ready.expose,h.tracks.full.1,bind_ok,count,h.length,ite_eq_left le_rfl,
    List.take_of_length_le h.length.le,full,unwrap]

def Covers (n : Nat) (index : β → Std.U32) (xs : List β) :=
  ∀ i < n, ∃ x ∈ xs, (index x).val = i

structure Built (size : Std.Usize) (index : β → Std.U32) (init : β → Result α)
    (owner : Nat → α) (xs : List β) (start final : Region α) : Prop where
  allocate : createRegion α size = ok start
  run : walk index init start xs = ok (visits index owner [] xs,final)
  initialized : Occupied size owner (finish index [] xs) final
  count : final.ready.count.val = size.val
  full : final.slots = ((List.range size.val).map owner).map some
  read : expose final = ok ((List.range size.val).map owner)

theorem coverage (valid : ∀ x ∈ xs, (index x).val < size.val ∧ init x = ok (owner (index x).val)) :
    ∃ start final, createRegion α size = ok start ∧
      walk index init start xs = ok (visits index owner [] xs,final) ∧
      Occupied size owner (finish index [] xs) final ∧
      (final.ready.count.val = size.val ↔ Covers size.val index xs) := by
  obtain ⟨start,alloc,h⟩ := region size owner
  obtain ⟨final,call,track⟩ := h.walk valid
  refine ⟨start,final,alloc,call,track,?_⟩
  rw [track.tracks.full.2]
  simp [Covers,finish_mem]

theorem build (valid : ∀ x ∈ xs, (index x).val < size.val ∧ init x = ok (owner (index x).val))
    (cover : Covers size.val index xs) : ∃ start final, Built size index init owner xs start final := by
  obtain ⟨start,final,alloc,run,track,iff⟩ := coverage valid
  obtain ⟨count,full,read⟩ := track.expose (track.tracks.full.2.mp (iff.mpr cover))
  exact ⟨start,final,alloc,run,track,count,full,read⟩

end LinkReference.Ready
