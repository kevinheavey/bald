import DriverRefusalWork
import Control_bald_resolve_symver

/-! The data moved by the Rest and Resolution constructors. Use the actual
U32 vector, including duplicates. Encode only representable extensions. -/
open Aeneas Aeneas.Std Result BindFinish
namespace LinkReference.Equivalence.DriverSavedCursor
open DriverProductionRefusal DriverRefusalWork
open bald_undefined_diagnose
set_option maxRecDepth 8192

structure Fields where
  first : Nat
  undefined : alloc.vec.Vec Std.U32

def Fields.ids (s : Fields) := s.undefined.val.map (·.val)

def extend (s : Fields) (n : Nat) : Result Fields :=
  let xs := List.range' s.first (n - s.first)
  if h : ∀ i ∈ xs, i < 2^32 then
    let tail : List Std.U32 := xs.pmap (fun i hi => UScalar.ofNatCore i hi) h
    let all := s.undefined.val ++ tail
    if room : all.length ≤ Usize.max then
      ok { s with undefined := alloc.vec.Vec.from all room }
    else fail .panic
  else fail .panic

theorem appended {s t : Fields} {n : Nat} (h : extend s n = ok t) :
    t.ids = s.ids ++ List.range' s.first (n - s.first) := by
  unfold extend at h
  dsimp only at h
  split at h
  · split at h
    · simp only [ok.injEq] at h; subst t
      simp [Fields.ids, List.map_pmap, UScalar.ofNatCore_val_eq]
    · simp at h
  · simp at h

theorem empty (s : Fields) : extend s s.first = ok s := by
  simp [extend, s.undefined.property, alloc.vec.Vec.val_from]

/- Empty Pending::apply. The only drop is of Pending itself. No access
to the BoundInputs containing the mutable global slice. -/
open Aeneas.Control Control_bald_resolve_symver in
def EmptyApply : Prop :=
    [0,1,2,14,21].map (fun i : Nat => fn_apply[i]?.join) =
    [some ⟨[.assign "_5" "&_1._0", .call "_4" "alloc::vec::{alloc::vec::Vec<T>}::is_empty<'209, (bald_input_types::GlobalId, bald_input_types::GlobalId), alloc::alloc::Global>(move _5)"], .jump 1⟩,
     some ⟨[], .switch (.value "move _4") [("true", 2), ("false", 3)] none⟩,
     some ⟨[.assign "_0" "()"], .jump 14⟩,
     some ⟨[.drop "conditional_drop[bald_resolve_symver::dynamic_defaults::Pending::{impl core::marker::Destruct for bald_resolve_symver::dynamic_defaults::Pending}::drop_glue<'257>] _1 -> bb21 (unwind: bb108)"], .jump 21⟩,
     some ⟨[], .ret⟩]

theorem applyEmpty : EmptyApply := by rfl

variable {σ δ : Type} [bald_resolve_assign.Foreign σ] [Foreign δ]
abbrev Row (σ : Type) [bald_resolve_assign.Foreign σ] := Assign.Global (σ := σ)
abbrev Output (δ : Type) [Foreign δ] := bald_resolve_types.Global (σ := δ)

def lost : bald_resolve_assign.bald_resolve_types.LostCopy → bald_resolve_types.LostCopy
  | .None => .None
  | .Weak => .Weak
  | .Strong => .Strong
  | .Unique => .Unique

/-- Other diagnostic fields are supplied by the cross-crate projection.
These two fields come directly from the same moved global. -/
def moveRow (other : Row σ → Output δ) (g : Row σ) : Output δ :=
  { other g with visibility := g.visibility, lost_copy := lost g.lost_copy }

def publish (j : Job δ) (other : Row σ → Output δ) (gs : alloc.vec.Vec (Row σ)) (s : Fields) : Job δ :=
  { j with res := { j.res with
      undefined := s.undefined
      undefined_tail := gs.len
      globals := alloc.vec.Vec.from (gs.val.map (moveRow other)) (by simp) } }

theorem moved (j : Job δ) (other : Row σ → Output δ) (gs : alloc.vec.Vec (Row σ)) (s : Fields) :
    FinalCopy gs.val (publish j other gs s) := by
  intro k g y a b
  simp only [publish,alloc.vec.Vec.from_val,List.getElem?_map,a,Option.map_some,Option.some.injEq] at b
  subst y
  refine ⟨rfl,?_⟩
  change lost g.lost_copy = .None ↔ _
  cases g.lost_copy <;> simp [lost]

#print axioms applyEmpty
#print axioms appended
#print axioms moved
end LinkReference.Equivalence.DriverSavedCursor
