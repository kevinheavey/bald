import UndefinedDiagnose

/-! In the no-GC projection, absence of either a per-file mask or a
section bit means retained. Check the defaults at the Rust lookup. -/
namespace LinkReference.Equivalence.DriverSuccessGates
open Aeneas Aeneas.Std Result bald_undefined_diagnose

abbrev Masks := Slice (Option (alloc.vec.Vec Bool))

def dropped (d : Masks) (f s : Nat) : Bool :=
  match d.val[f]? with
  | some (some bits) => bits.val.getD s false
  | _ => false

def kept (d : Masks) (f s : Nat) : Bool := !(dropped d f s)

theorem lookup (d : Masks) (f s : Std.Usize) :
    bald_undefined_collect.is_discarded d f s = ok (dropped d f.val s.val) := by
  cases row : d.val[f.val]? with
  | none => simp [bald_undefined_collect.is_discarded,core.slice.Slice.get,
      core.slice.index.Usize.get,row,dropped]
  | some mask =>
    cases mask with
    | none => simp [bald_undefined_collect.is_discarded,core.slice.Slice.get,
        core.slice.index.Usize.get,row,dropped]
    | some bits =>
      cases hit : bits.val[s.val]? <;>
        simp [bald_undefined_collect.is_discarded,core.slice.Slice.get,core.slice.index.Usize.get,
          row,dropped,alloc.vec.Vec.deref,hit,core.option.Option.copied,
          core.option.Option.unwrap_or,List.getD]

theorem retained (d : Masks) (f s : Std.Usize) :
    kept d f.val s.val = true ↔ bald_undefined_collect.is_discarded d f s = ok false := by
  rw [lookup]
  simp [kept]

#print axioms lookup
#print axioms retained
end LinkReference.Equivalence.DriverSuccessGates
