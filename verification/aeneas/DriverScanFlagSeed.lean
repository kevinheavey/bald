import DriverGlobalFlagsExtractScan
import DriverScanPrepareExtractSeeds

/-! One serial flag walk per first scan. The caller and builder have different
extractions. The public result of the walk is the translated vector, with
no default on error. The successful borrow is its own slice. -/
open Aeneas Aeneas.Std Result AllPaths
namespace LinkReference.Equivalence.DriverScanFlagSeed
open DriverGlobalFlagsExtract DriverProductionFlags
open DriverScanPrepareExtract (Call productionCall)

structure Walk (ρ : Type) [bald_reloc.Foreign ρ] where
  files : Slice (bald_reloc.bald_input_types.ObjectFile (σ := ρ))
  r : bald_reloc.bald_resolve_types.Resolution (σ := ρ)
  weak : Option Bool
  ahead : Bool
  dead : Nat → Bool

variable {ρ : Type} [bald_reloc.Foreign ρ] (s : Walk ρ)

def Walk.call := productionCall (s.weak == some true)

/-- Pass the actual call operands to the extracted serial branch. -/
def Walk.run (c : Call) : Bytes :=
  execute s.files s.r (match c.preemptible with | .defaultSet => emptyExports)
    ⟨c.loaderWeak.toBitVec⟩ c.ignoredStrong c.switches s.ahead s.dead

theorem result :
    s.run s.call = collect (s.call.policy s.files s.r) 0 s.r.globals.val :=
  built s.files s.r (s.weak == some true) s.ahead s.dead

/-- Packaging the returned list as a Vec cannot introduce an error on
a successful walk. No size test is used to recover from a failed walk. -/
def Walk.vector : Result (alloc.vec.Vec Std.U8) := do
  let fs ← s.run s.call
  if h : fs.length ≤ Usize.max then ok (alloc.vec.Vec.from fs h) else fail .panic

theorem vector_ok (v : alloc.vec.Vec Std.U8) :
    s.vector = ok v ↔ s.run s.call = ok v.val := by
  constructor
  · unfold Walk.vector
    refine Every.step (P := fun v => s.run s.call = ok v.val) (fun fs h => ?_) v
    split
    · exact Every.value (by simpa using h)
    · intro _ e; simp at e
  · intro h
    simp [Walk.vector,h,v.property]

theorem returns {fs : List Std.U8} (h : s.run s.call = ok fs) :
    ∃ v, s.vector = ok v ∧ v.val = fs := by
  have len := (collected (s.call.policy s.files s.r) rfl 0 _ _ ((result s).symm.trans h)).1
  have bound : fs.length ≤ Usize.max := len ▸ s.r.globals.property
  refine ⟨alloc.vec.Vec.from fs bound,(vector_ok _ _).mpr ?_,by simp⟩
  simpa using h

theorem failed (e : Error) (h : s.run s.call = fail e) : s.vector = fail e := by
  simp [Walk.vector,h]

theorem diverged (h : s.run s.call = div) : s.vector = div := by
  simp [Walk.vector,h]

/-- ID and exact byte, not merely the reduction of the entire list. -/
private theorem atRow (p : bald_reloc.FlagPolicy (σ := ρ)) (n : Nat)
    (gs : List bald_reloc.bald_resolve_types.Global) :
    Every (collect p n gs) fun fs =>
      ∀ j g, gs[j]? = some g →
        ∃ (lt : n+j < 2^UScalarTy.Usize.numBits), ∃ id f,
          bald_reloc.bald_input_types.GlobalId.from_usize_unchecked (Std.Usize.ofNatCore (n+j) lt) =
            ok id ∧ bald_reloc.global_flags_of p (id,g) false = ok f ∧ fs[j]? = some f := by
  induction gs generalizing n with
  | nil => exact Every.value (by simp)
  | cons g gs ih =>
    rw [collect]
    split
    · refine Every.step fun id hid => ?_
      simp only [lookup,bind_ok]
      refine Every.step fun f hf => Every.step fun fs hs => Every.value ?_
      intro j x hx
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hx
        subst x
        exact ⟨_,id,f,hid,hf,rfl⟩
      | succ j =>
        rw [List.getElem?_cons_succ] at hx ⊢
        rw [show n+j.succ = n+1+j by omega]
        exact ih _ _ hs j x hx
    · intro _ e; simp at e

theorem slot_byte (size : Fits s.r.globals.val.length)
    {v : alloc.vec.Vec Std.U8} (h : s.vector = ok v) (j : Nat) (g)
    (atIndex : s.r.globals.val[j]? = some g) :
    SafeSlot j ∧ ∃ (id : bald_reloc.bald_input_types.GlobalId), ∃ f, id.val = j ∧
      bald_reloc.global_flags_of (s.call.policy s.files s.r) (id,g) false = ok f ∧
      v.val[j]? = some f := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp atIndex
  have safe := slot size lt
  obtain ⟨_,i,ii,val⟩ := safe.2
  have run := (result s).symm.trans ((vector_ok s v).mp h)
  have here := atRow _ _ _ _ run j g atIndex
  simp only [Nat.zero_add] at here
  obtain ⟨_,k,f,ik,hf,pos⟩ := here
  have same : i = k := by simpa using ii.symm.trans ik
  exact ⟨safe,k,f,same ▸ val,hf,pos⟩

#print axioms result
#print axioms vector_ok
#print axioms returns
#print axioms failed
#print axioms diverged
#print axioms slot_byte
end LinkReference.Equivalence.DriverScanFlagSeed
