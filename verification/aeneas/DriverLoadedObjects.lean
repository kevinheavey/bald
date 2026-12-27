import DriverLoadedObjectsFiles
import DriverEagerPopulation

/-! Discharge the materializer field of Fresh. Other observations, including
selection and the report and trace callbacks, come from Ordinary. The bound
is exactly the bound checked at the 64-bit MIR projection. -/
namespace DriverLoadedObjects
open Aeneas Aeneas.Std
open DriverEagerPopulation
open bald_input_materialize (Foreign)

variable {σ α : Type} [Foreign σ] [bald_input_materialize.Calls σ]
  (v : View σ α) (par : bald_par.Par) (storage : SharedTypes.bald_input_storage.LinkStorage (σ := σ))
  (kind : DriverPrepareLoaded.OutputKind)

/-- The selector cut carries the object of each eager occurrence. Supply its
loaded representation from the actual earlier Rust call. On either error
there is no successful observation. -/
def production (c : Calls α) : Calls α :=
  { c with materializePreIndexed := fun xs live pre => do
      let (ys,_) ← materialize v par storage c.lld (decide (kind = .Relocatable)) xs
      indexed v par storage ys xs live pre }

variable {c : Calls α} {xs : List α}

theorem live (fit : xs.length ≤ Usize.max) :
    (production v par storage kind c).materializePreIndexed xs (allLive xs) c.pre =
      some ⟨xs, [], List.range xs.length, []⟩ := by
  simp only [production,direct v par storage c.lld _ xs fit]
  exact eager v par storage _ xs c.pre (alloc.vec.Vec.from_val _ _)

omit [bald_input_materialize.Calls σ] [Foreign σ] in
theorem fits (wide : System.Platform.numBits = 64) (h : Ordinary c xs) :
    xs.length ≤ Usize.max := by
  have small := h.fits
  simp [Usize.max,Usize.numBits,wide]
  omega

theorem fresh (wide : System.Platform.numBits = 64) (h : Ordinary c xs) :
    Fresh (production v par storage kind c) xs := by
  refine ⟨?_,live v par storage kind (fits wide h)⟩
  cases h
  constructor <;> assumption

theorem population (wide : System.Platform.numBits = 64) (h : Ordinary c xs) :
    ∃ counts, prepareLoaded (production v par storage kind c) xs =
      some ⟨xs,List.range xs.length,[],[],none,[],none,c.undefined,none,counts,none⟩ :=
  prepared (fresh v par storage kind wide h)

#print axioms live
#print axioms fits
#print axioms fresh
#print axioms population
end DriverLoadedObjects
