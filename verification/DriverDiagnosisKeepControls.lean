import DriverDiagnosisKeep

/-! Controls at the two readers. The selector laws are rfl for the
BaldStage.Binding constructor. Test individual slots, even when all
vector lengths and the discard mask agree. -/
namespace LinkReference.Equivalence.DriverDiagnosisKeep.Controls
open DriverProductionObserve

variable {T : LinkRoutes.Types} {ε G P R Z L Global Row Id Converted : Type}
  (v : Fields R Z Global Row Id Converted T.Binding)
  (r : Sites T ε G P R (Stored P R Z) L)
  {pop : P} {j : R} {z : Z} {back : Z → Z}

theorem global (globals : T.Binding → List Converted)
    (get : ∀ gs fs m, globals (v.make gs fs m) = gs)
    (view : r.binding j = v.read j (v.res j)) (i : Nat)
    (changed : (v.globals z)[i]?.map v.convert ≠
      (v.globals (v.res j))[i]?.map v.convert) :
    (install v r).postBinding ⟨pop,j,z,back⟩ ≠ r.binding j := by
  intro same
  rw [view] at same
  have eq := congrArg globals same
  change globals (v.read j z) = globals (v.read j (v.res j)) at eq
  simp only [Fields.read,get] at eq
  apply changed
  simpa only [List.getElem?_map] using congrArg (fun xs => xs[i]?) eq

theorem fileSlot (files : T.Binding → List (List Id))
    (get : ∀ gs fs m, files (v.make gs fs m) = fs)
    (view : r.binding j = v.read j (v.res j)) (file sym : Nat)
    (changed : ((v.fileGlobals z)[file]?.bind fun row => (v.ids row)[sym]?) ≠
      ((v.fileGlobals (v.res j))[file]?.bind fun row => (v.ids row)[sym]?)) :
    (install v r).postBinding ⟨pop,j,z,back⟩ ≠ r.binding j := by
  intro same
  rw [view] at same
  have eq := congrArg files same
  change files (v.read j z) = files (v.read j (v.res j)) at eq
  simp only [Fields.read,get] at eq
  apply changed
  simpa only [List.getElem?_map,Option.bind_map,Function.comp_def] using
    congrArg (fun xs : List (List Id) => xs[file]?.bind fun row => row[sym]?) eq

theorem reversed {a : R} {d : Stored P R Z} {u w : T.Object}
    (packed : r.bind pop = .ok j) (returned : r.diagnose pop j = .ok ⟨pop,j,z,back⟩)
    (bound : r.bind pop = .ok a) (ok : r.diagnose pop a = .ok d)
    (order : r.objects pop = [u,w]) (distinct : u ≠ w) :
    (install v r).postObjects d ≠ [w,u] := by
  obtain ⟨_,_,same,_⟩ := stored v r packed returned bound ok
  rw [same,order]
  exact fun eq => distinct (List.cons.inj eq).1

#print axioms global
#print axioms fileSlot
#print axioms reversed
end LinkReference.Equivalence.DriverDiagnosisKeep.Controls
