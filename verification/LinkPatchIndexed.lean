import LinkPatchPreflight

/-! The field checker visits every literal byte, including large raw
sections. Index each contribution once so successive reads do not
traverse an ever longer list prefix. -/
namespace LinkPatch.Selection
open Relr.Elf Relr.Store LinkPlan LinkLayout LinkReference LinkObjects

structure Indexed where
  start : Nat
  data : Array Nat
  holes : List Window

def index (c : Copy) : Indexed := ⟨c.base,c.input.toArray,c.windows⟩

def indexed (f : File) (ops : List Indexed) (p : Nat) : Nat :=
  match ops.find? (fun c => decide (c.start ≤ p ∧ p < c.start + c.data.size)) with
  | none => f p
  | some c =>
    let i := p - c.start
    if protectedAt c.holes i then f p else c.data[i]?.getD 0

theorem lookup (f : File) (ops : List Copy) :
    indexed f (ops.map index) = projected f ops := by
  funext p
  unfold indexed projected
  rw [List.find?_map]
  have same : (fun c : Indexed => decide (c.start ≤ p ∧ p < c.start+c.data.size)) ∘ index =
      owns p := by
    funext c
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,index,owns,decide_eq_true_eq,List.size_toArray]
  rw [same]
  cases ops.find? (owns p) <;> simp [index]

def indexedCheck (old : ByteArray) (bs : List Body) (j : Job) (l : Layout) : Bool :=
  let fs := fields j l
  ready old bs && LinkResolve.valid j.source.input && covered j.source l &&
  checkFields old.size fs && (
    let inputs := (bs.map Body.copy).map index
    fs.all fun f => decide (Holds (indexed (bytes old) inputs) f))

theorem indexed_eq (old : ByteArray) (bs : List Body) (j : Job) (l : Layout) :
    indexedCheck old bs j l = preflight old bs j l := by
  simp only [indexedCheck,preflight,lookup]

end LinkPatch.Selection
