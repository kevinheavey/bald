import LinkReadyState

/-! A region models the initialized part of each global slot. The
payload can be the immutable name projection. On a first visit, write
the payload before setting the ready bit. Only an already initialized
slot can supply a repeated visit. -/
open Aeneas Aeneas.Std Result KeyNumbers.bald_resolve_shard_state
namespace LinkReference.Ready
set_option maxHeartbeats 3300000

structure Region (α : Type) where
  ready : InitializedGlobals
  slots : List (Option α)

variable {α : Type}

def createRegion (α : Type) (size : Std.Usize) : Result (Region α) := do
  let ready ← InitializedGlobals.impl.new size
  ok ⟨ready,List.replicate size.val none⟩

def touch (s : Region α) (id : Std.U32) (init : Unit → Result α) :
    Result ((Bool × α) × Region α) := do
  let i ← ShardGlobalId.impl.index id
  if i.val < s.slots.length then
    let fresh ← InitializedGlobals.impl.missing s.ready id
    if fresh then
      let value ← init ()
      let slots := s.slots.set i.val (some value)
      let ready ← InitializedGlobals.impl.mark s.ready id
      ok ((true,value),⟨ready,slots⟩)
    else
      match s.slots[i.val]? with
      | some (some value) => ok ((false,value),s)
      | _ => fail .panic
  else fail .assertionFailure

structure Occupied (size : Std.Usize) (owner : Nat → α) (seen : List Nat)
    (s : Region α) : Prop where
  tracks : Tracks size.val seen s.ready
  length : s.slots.length = size.val
  atSlot : ∀ i < size.val, s.slots[i]? = some (if i ∈ seen then some (owner i) else none)

def extend (seen : List Nat) (i : Nat) := if i ∈ seen then seen else i::seen

variable {size : Std.Usize} {owner : Nat → α} {seen : List Nat} {s : Region α}
    {id : Std.U32} {init : Unit → Result α}

theorem region (size : Std.Usize) (owner : Nat → α) :
    ∃ s, createRegion α size = ok s ∧ Occupied size owner [] s := by
  obtain ⟨z,call,tracks⟩ := start size
  refine ⟨⟨z,List.replicate size.val none⟩,?_,tracks,List.length_replicate,?_⟩
  · rw [createRegion,call,bind_ok]
  · intro i lt
    simp [lt]

theorem Occupied.reuse (h : Occupied size owner seen s) (init : Unit → Result α)
    (lt : id.val < size.val) (live : id.val ∈ seen) :
    s.slots[id.val]? = some (some (owner id.val)) ∧
    touch s id init = ok ((false,owner id.val),s) := by
  have old := h.atSlot _ lt
  rw [ite_eq_left live] at old
  refine ⟨old,?_⟩
  simp only [touch,ShardGlobalId.impl.index,bind_ok,Keys.wide,h.length,
    ite_eq_left lt,h.tracks.query lt,live,old]
  simp

theorem Occupied.write (h : Occupied size owner seen s) (lt : id.val < size.val)
    (fresh : id.val ∉ seen) (value : init () = ok (owner id.val)) :
    s.slots[id.val]? = some none ∧ ∃ after, touch s id init = ok ((true,owner id.val),after) ∧
      Occupied size owner (id.val::seen) after := by
  have old := h.atSlot _ lt
  rw [ite_eq_right fresh] at old
  obtain ⟨z,call,tracks⟩ := h.tracks.first (by scalar_tac) lt fresh
  let slots := s.slots.set id.val (some (owner id.val))
  refine ⟨old,⟨z,slots⟩,?_,tracks,by simp [slots,h.length],?_⟩
  · simp [touch,ShardGlobalId.impl.index,h.length,lt,h.tracks.query lt,fresh,
      value,call,slots]
  · intro i bound
    change slots[i]? = _
    unfold slots
    by_cases same : i = id.val
    · subst i
      rw [List.getElem?_set_self (by rw [h.length]; exact lt)]
      simp
    · rw [List.getElem?_set_ne (Ne.symm same),h.atSlot _ bound]
      simp [same]

end LinkReference.Ready
