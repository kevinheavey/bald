import WasmCodeStage
import WasmLinkSmallNumbers

/-! What layout says of the numbers of functions, for stage `Code`: `emit` writes the bodies in the order of the numbers. -/
open Aeneas Aeneas.Std Result
open WasmLink.Meaning
namespace WasmBody

/-- An object and a function of it, without the sizes of machine words. -/
def rowOf (k : Key) : Row := (k.1.val, k.2.val)

/-- **The functions are `Listed`** if their numbers are places in the list of keys, and the module has as many imported functions as layout counted. -/
theorem listed_of {a : Assigned} {x : Selected} {l : Link} {im : Image} {out : WasmLink.Module} {keys : List Key} {imported first middle signatures : Nat}
    (places : FunctionsAt (keys.map rowOf) imported first middle signatures (a.item .func)) (fits : a.Fits x l im) (imports : (importsOf out isFunc).size = imported) :
    Listed keys first middle signatures x.object l im out := by
  intro f i n at_
  rw [fits.number] at at_
  obtain ⟨file, hf, at_⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨j, own, at_⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨q, there, value⟩ := places _ _ at_
  rw [List.getElem?_map] at there
  obtain ⟨k, key, same⟩ := Option.map_eq_some_iff.mp there
  injection same with one two
  exact ⟨file, j, hf, own, q, k, key, one, two, by rw [imports]; exact value⟩

/-- The function of the small link is the first in the list. -/
theorem small_listed : Listed [(0#usize, 0#usize)] 0 0 0 id WasmLink.Small.link WasmLink.Small.image WasmLink.Small.out :=
  listed_of (x := WasmLink.Small.selected) (imported := 0) WasmLink.Small.function_at WasmLink.Small.assigns (by with_unfolding_all rfl)

#print axioms listed_of
#print axioms small_listed
end WasmBody
