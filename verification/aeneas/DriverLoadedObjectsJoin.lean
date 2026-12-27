import DriverLoadedObjects
import DriverPrepareLoaded

/-! At the prepare_link_expanded dispatch use the actual raw operand, Par,
storage accessor and flags. The projection of prepare_population omits the
old IR slot, so the assignment proof allows every previous value. -/
namespace DriverLoadedObjects
open Aeneas Aeneas.Std
open DriverPrepareLoaded DriverEagerPopulation

variable {σ α H : Type} [bald_input_materialize.Foreign σ] [bald_input_materialize.Calls σ]
  (v : View σ α) (worker : H → bald_par.Par)
  (arena : H → SharedTypes.bald_input_storage.LinkStorage (σ := σ))

private def object : RawInput α → Option α
  | .Object x => some x
  | _ => none

private theorem directRaw (xs : List α) :
    (xs.map RawInput.Object).mapM object = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.mapM_cons,ih]; rfl

abbrev Site (H α σ : Type) [bald_input_materialize.Foreign σ] :=
  Dispatch H α (Loaded σ) (Prepared α)

/-- Resolve just the direct arm. A cache-recorder operand is not storage. -/
def response (d : Option (Site H α σ)) : Option (List (Loaded σ) × Unclaimed) := do
  let .materialize_partial par (.storage ctx) raw lld capture _ ← d | none
  let xs ← raw.mapM object
  let (ys,ir) ← materialize v (worker par) (arena ctx) lld capture xs
  return (ys.val,ir)

variable (f : Frame H) {c : Calls α} {xs : List α}

/-- A single ld_lld flag for the two caller projections. Relocatable
output requests capture, but ordinary objects never supply any IR. -/
theorem gnu (wide : System.Platform.numBits = 64) (flag : f.ld_lld = c.lld)
    (h : Ordinary c xs) :
    let d : Option (Site H α σ) := prepare_link_expanded f (xs.map RawInput.Object)
    let par := worker f.par
    let storage := arena f.input_context
    ∃ ys, materialize v par storage false (decide (f.output_kind = .Relocatable)) xs = some (ys,none) ∧
      ys.val = (xs.map v.file).map bald_input_materialize.bald_input_types.LoadedFile.Eager ∧
      response v worker arena d = some (ys.val,none) ∧
      (production v par storage f.output_kind c).materializePreIndexed xs =
        indexed v par storage ys xs := by
  intro d par storage
  have run := direct v par storage false (decide (f.output_kind = .Relocatable)) xs (fits wide h)
  refine ⟨_,run,by simp,?_,?_⟩
  · rw [show d = _ from ordinary f xs]
    simp only [response,flag,h.gnu,Option.bind_eq_bind,Option.bind,directRaw]
    rw [run]
    rfl
  · funext live pre
    simp [production,h.gnu,run]

/-- Feed the observed loaded argument back to the population projection.
The projection carries the original occurrence metadata alongside the
returned vector. Only the earlier IR slot is left unspecified. -/
def consume (c : Calls α) (xs : List α) (previous : Unclaimed)
    (result : Option (List (Loaded σ) × Unclaimed)) : Option (PreparedLink (Prepared α)) := do
  let (loaded,_) ← result
  if h : loaded.length ≤ Usize.max then
    let ys := alloc.vec.Vec.from loaded h
    let run := indexed v (worker f.par) (arena f.input_context) ys
    let p ← prepareLoaded { c with materializePreIndexed := run } xs
    return ⟨p,previous⟩
  else none

theorem join (wide : System.Platform.numBits = 64) (flag : f.ld_lld = c.lld)
    (h : Ordinary c xs) (previous : Unclaimed) :
    let d : Option (Site H α σ) := prepare_link_expanded f (xs.map RawInput.Object)
    let result := response v worker arena d
    ∃ counts, atJoin d result (consume v worker arena f c xs previous result) =
      some ⟨⟨xs,List.range xs.length,[],[],none,[],none,c.undefined,none,counts,none⟩,none⟩ := by
  obtain ⟨ys,_,shape,res,_⟩ := gnu v worker arena f wide flag h
  let run := indexed v (worker f.par) (arena f.input_context) ys
  have ready : Fresh { c with materializePreIndexed := run } xs := by
    refine ⟨?_,eager v _ _ ys xs c.pre shape⟩
    cases h
    constructor <;> assumption
  obtain ⟨counts,ok⟩ := prepared ready
  dsimp only
  refine ⟨counts,?_⟩
  rw [assignment,res]
  simp only [consume,Option.bind_eq_bind,Option.bind,dite_eq_left ys.property]
  have same : alloc.vec.Vec.from ys.val ys.property = ys :=
    alloc.vec.Vec.ext _ _ (alloc.vec.Vec.from_val _ _)
  rw [same]
  unfold run at ok
  rw [ok]
  rfl

#print axioms gnu
#print axioms join
end DriverLoadedObjects
