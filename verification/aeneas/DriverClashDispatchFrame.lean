import DriverClashDispatchSplit
import DriverIndexedClashSite

/-! The captured names and policy, two catalog views of the reporter
inputs and the non-error fields of ShardOut are external. Build the
mutable arguments separately for every enumerated pair of slices. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverClashDispatch
open DriverIndexedClash DriverClashJoin DriverProductionDuplicate DriverNumberedOrigins
open bald_resolve_walk.bald_resolve_shard_state
open bald_resolve_walk.bald_resolve_shard_state.first_uses

variable {ω τ ρ : Type} [bald_resolve_walk.Foreign ω] [reporter_walk.Foreign τ]
  [reporter_walk.Calls τ] [bald_resolve_shard_state.Foreign ρ]

structure Captures (ω τ ρ : Type) [bald_resolve_walk.Foreign ω] [reporter_walk.Foreign τ]
    [reporter_walk.Calls τ] [bald_resolve_shard_state.Foreign ρ] where
  inputs : bald_resolve_walk.Inputs (σ := ω)
  storage : bald_resolve_walk.region.Names (σ := ω)
  exclude : Bool
  receiver : Receiver τ
  convert : Names ω τ
  rest : Item ω → bald_resolve_shard_state.ShardOut (σ := ρ)

private def slice {A : Type} (xs : List A) : Slice A :=
  if h : xs.length ≤ Std.Usize.max then .from xs h else .new _

private theorem exactSlice {A : Type} {xs : List A} (h : xs.length ≤ Std.Usize.max) :
    (slice xs).val = xs := by simp [slice,h]

private def initial {A : Type} (xs : FirstWrites.Cells A) : InitializedGlobals :=
  match (FirstUses.new xs).match with
  | .ok (⟨_,bits⟩,_) => bits
  | _ => ⟨alloc.vec.Vec.new _,0#usize⟩

private theorem initialized {A : Type} (xs : FirstWrites.Cells A)
    (empty : ∀ x ∈ xs.val, x = none) :
    FirstWrites.Fits xs (initial xs) := by
  obtain ⟨bits,back,eq,fit⟩ := FirstWrites.new_fits xs empty
  simp only [initial,eq]
  exact fit

def setup (c : Captures ω τ ρ) : Setup ω τ ρ where
  inputs := c.inputs
  storage := c.storage
  exclude := c.exclude
  frame q :=
    let cells := slice q.2.1.2
    { state := ⟨⟨Slice.new _,Slice.new _,0#usize⟩,cells,initial cells⟩
      sections := slice q.2.2
      notes := ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩
      receiver := { c.receiver with
        shard := DriverBindNumbering.index q.1, unique_sources := none
        errors := alloc.vec.Vec.new _, places := alloc.vec.Vec.new _ }
      names := c.convert
      rest := c.rest q }

variable {ns : Slice DriverBindRegions.Row} {t : DriverBindRegions.Trace (DriverIndexedClash.Cell ω)}
    {q : Item ω} {j : Nat}

theorem itemAt (part : Partition ns t) (lt : j < ns.val.length) :
    ∃ row walk, ns.val[j]? = some row ∧ t.calls[j]? = some walk ∧
      (items ns t).val[j]? = some (j,((row,walk.globals),walk.sections)) := by
  have ht : j < t.calls.length := by rwa [part.count]
  exact ⟨_,_,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem ht,
    DriverIndexedClash.position (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem ht)⟩

theorem length (part : Partition ns t) :
    (items ns t).val.length = ns.val.length := by
  simp [items,Drain.work,numbers,globals,sections,part.count]

theorem atIndex (part : Partition ns t) (hit : (items ns t).val[j]? = some q) :
    q.1 = j ∧ q.2.1.2.length ≤ Std.Usize.max ∧ q.2.2.length ≤ Std.Usize.max ∧
      ∀ c ∈ q.2.1.2, c = none := by
  obtain ⟨_,w,_,hw,eq⟩ := itemAt part ((List.getElem?_eq_some_iff.mp hit).1.trans_eq (length part))
  obtain rfl := Option.some.inj (hit.symm.trans eq)
  exact ⟨rfl,part.spaces w (List.mem_of_getElem? hw)⟩

theorem slices (c : Captures ω τ ρ) (part : Partition ns t) (mem : q ∈ (items ns t).val) :
    ((setup c).frame q).state.cells.val = q.2.1.2 ∧ ((setup c).frame q).sections.val = q.2.2 := by
  obtain ⟨_,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,g,s,_⟩ := atIndex part hit
  exact ⟨exactSlice g,exactSlice s⟩

theorem prepared (c : Captures ω τ ρ) (part : Partition ns t)
    (sixteen : ns.val.length = 16)
    (matched : DriverClashesBridge.Production.view c.receiver.inputs =
      DriverClashesBridge.Walk.view (strict c.inputs))
    (regular : Regular (strict c.inputs) ((setup c).whereAt ns j).walk)
    (hit : (items ns t).val[j]? = some q) :
    DriverIndexedClash.Prepared ns (setup c) q := by
  obtain ⟨idx,_,_,clean⟩ := atIndex part hit
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  rw [length part,sixteen,← idx] at lt
  obtain ⟨cells,space⟩ := slices c part (List.mem_of_getElem? hit)
  refine ⟨cells,space,clean,initialized _ ?_,matched,DriverBindNumbering.shard_index lt,rfl,?_⟩
  · rw [← cells] at clean
    exact clean
  · rw [idx]; exact regular

#print axioms itemAt
#print axioms length
#print axioms atIndex
#print axioms slices
#print axioms prepared
end LinkReference.Equivalence.DriverClashDispatch
