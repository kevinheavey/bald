import DriverKeptGate
import DriverSuccessGatesMasks

/-! Specialize the no-GC handoff to the translated diagnostic slice.
The gate ranges over Nat. On machine indices it also determines the
result of the Rust is_discarded call, including both missing defaults. -/
namespace LinkReference.Equivalence.DriverKeptGate
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverSuccessGates (Masks)
open DriverProductionObserve (Sites)

def vectors : View Masks (alloc.vec.Vec Bool) := ⟨(·.val),(·.val)⟩

theorem flattened (d : Masks) :
    DriverSuccessGates.kept d = DriverComdatPrep.kept (masks vectors d) := by
  rw [← lookup]
  funext f s
  simp only [DriverSuccessGates.kept,DriverSuccessGates.dropped,discarded,vectors]
  cases d.val[f]? with
  | none => rfl
  | some row => cases row <;> rfl

variable {T : LinkRoutes.Types} {ε G P R D L A : Type}
  {q : DriverComdatPrep.Projection T ε} {t : LinkRoutes.Calls T}
  {x : T.Settings} {us : List T.Object} {pop : P}
  {k : Carrier A Masks R} {r : Sites T ε G P R D L}

/-- Rewrite the entire native record in pilot, including the Entry
and Prepared arguments, to the translated mask reader. -/
theorem observed (k : Carrier A Masks R) (r : Sites T ε G P R D L) :
    observe vectors k r = {r with kept := fun a => DriverSuccessGates.kept (k.read a)} := by
  unfold observe
  congr 1
  funext a
  exact (lookup vectors (k.read a)).trans (flattened (k.read a)).symm

/-- Use the returned slice for the native observation, without
requiring an equation about the mask of any successful job. -/
theorem translated (p : DriverProductionObserve.Prepared (DriverComdatPrep.table q t) x us)
    (slice : T.Dropped → Masks) (view : q.masks = masks vectors ∘ slice)
    (site : Site k r pop slice (t.collects x))
    (comdat : r.comdat pop = .ok p.dropped) :
    let n := {r with kept := fun a => DriverSuccessGates.kept (k.read a)}
    let c := DriverComdatPrep.table q t
    (∀ a, n.bind pop = .ok a → k.read a = slice p.dropped) ∧
    (∀ a, n.bind pop = .ok a → n.kept a = c.kept p.dropped) ∧
    ∀ a, n.bind pop = .ok a → ∀ f s : Std.Usize,
      c.kept p.dropped f.val s.val = true ↔
        bald_undefined_collect.is_discarded (k.read a) f s = ok false := by
  have same := payload p site comdat
  have gate := kept (v := vectors) p site comdat q.masks (congrFun view.symm p.dropped) rfl
  rw [observed] at gate
  refine ⟨same,gate,?_⟩
  intro a bound f s
  rw [← gate a bound]
  exact DriverSuccessGates.retained (k.read a) f s

#print axioms flattened
#print axioms observed
#print axioms translated
end LinkReference.Equivalence.DriverKeptGate
