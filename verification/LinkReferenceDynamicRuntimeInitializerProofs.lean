import LinkReferenceDynamicRuntimeBindings

/-! For each symbolic callback in loader order, the two reopened
graphs select the same function and owner through their own hashes.
The dependency batch proof covers the installed address. -/
namespace LinkReference.Dynamic.RuntimeCompare.Application.Initializers
open Relr.Dynamic
open TlsUse.Dependencies

def Resolved (os : List Object) (s : Site) (k : Binding) :=
  ∃ ref w, Runtime.atIndex s.image s.row.index = some ref ∧ w ∈ Runtime.entries os ∧
    SelectedWith false ((Runtime.entries os).map Runtime.Entry.sym) ref.sym w.sym ∧
    k = binding s ref w

private theorem resolved {os : List Object} {s : Site} {k : Binding} (ok : key os s = some k) :
    Resolved os s k := by
  cases row : Runtime.atIndex s.image s.row.index with
  | none => simp [key,row] at ok
  | some ref =>
    cases hit : Runtime.choose false (Runtime.entries os) ref.sym with
    | error _ => simp [key,row,hit,Except.toOption] at ok
    | ok result =>
      cases result with
      | none => simp [key,row,hit,Except.toOption] at ok
      | some w =>
        obtain ⟨hw,sel⟩ := Runtime.chosen hit
        exact ⟨ref,w,row,hw,sel,by simpa [key,row,hit,Except.toOption] using ok.symm⟩

theorem sameCallbacks {x : Subject} {b : ByteArray} {p : Pair x b} (a : Agreement p) :
    (sites a.left).length = (sites a.right).length ∧
    ∀ (i : Nat) l, (sites a.left)[i]? = some l →
      ∃ r k, (sites a.right)[i]? = some r ∧
        Resolved (p.left.obj::a.left.libs) l k ∧ Resolved (p.right.obj::a.right.libs) r k := by
  obtain ⟨length,paired⟩ := a.callbacks
  refine ⟨length,?_⟩
  intro i l first
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp first
  have within : i < (sites a.right).length := length ▸ lt
  let r := (sites a.right)[i]
  have second : (sites a.right)[i]? = some r := List.getElem?_eq_getElem within
  have pair : (l,r) ∈ (sites a.left).zip (sites a.right) := by
    apply List.mem_iff_getElem?.mpr
    exact ⟨i,by simp [List.zip,List.getElem?_zipWith,first,second]⟩
  obtain ⟨k,hk,other⟩ := paired _ pair
  exact ⟨r,k,second,resolved hk,resolved other⟩

end LinkReference.Dynamic.RuntimeCompare.Application.Initializers
