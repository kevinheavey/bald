import DriverDuplicateRegular

/-! Characterize the duplicate arm of the claim by consistency of the
strong-owner observations used in DriverDuplicateRegular.driven_refused. -/
namespace LinkReference.Equivalence.DriverAuditRefusal
open CoreLink SystemLink SystemLink.Meaning
open DriverDuplicateRegular (Owns)

/-- Keep exactly the file/drop pairs inspected by Choosing.Twice. -/
def rows (c : Choosing) : List (Array (Offer Claim)) :=
  List.zipWith (fun f s => (f.summary s).offers) c.files.toList c.dropped.toList

private theorem row {c : Choosing} {i : Nat} {os : Array (Offer Claim)} :
    (rows c)[i]? = some os ↔ ∃ f s, c.files[i]? = some f ∧ c.dropped[i]? = some s ∧
      (f.summary s).offers = os := by
  simp only [rows,List.getElem?_zipWith,Array.getElem?_toList]
  cases c.files[i]? <;> cases c.dropped[i]? <;> simp

/-- This is consistency of a partial function, with no assumptions on
what binding returns. Two different symbol numbers in one file count too. -/
theorem owns_iff (c : Choosing) : (∃ owner, Owns (rows c) owner) ↔ ¬ c.Twice := by
  classical
  constructor
  · rintro ⟨owner,h⟩ ⟨n,i,j,x,y,a,b,s,t,ne,ha,hs,hb,ht,hx,hy⟩
    have l := h i _ (row.mpr ⟨a,s,ha,hs,rfl⟩) n x hx
    have r := h j _ (row.mpr ⟨b,t,hb,ht,rfl⟩) n y hy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (l.symm.trans r))
    simp at ne
  · intro single
    let has (n : String) (p : Nat × Nat) := ∃ os, (rows c)[p.1]? = some os ∧
      (⟨n,p.2,.regular false⟩ : Offer Claim) ∈ os
    refine ⟨fun n => if e : ∃ p, has n p then some e.choose else none,?_⟩
    intro i os hi n x hx
    have e : ∃ p, has n p := ⟨(i,x),os,hi,hx⟩
    simp only [dite_eq_left e]
    obtain ⟨other,hj,hy⟩ := e.choose_spec
    obtain ⟨a,s,ha,hs,rfl⟩ := row.mp hi
    obtain ⟨b,t,hb,ht,rfl⟩ := row.mp hj
    rcases Nat.lt_trichotomy i e.choose.1 with lt | eq | gt
    · exact False.elim (single ⟨n,_,_,_,_,a,b,s,t,.inl lt,ha,hs,hb,ht,hx,hy⟩)
    · have same : x = e.choose.2 := Classical.byContradiction fun ne =>
        single ⟨n,_,_,_,_,a,b,s,t,.inr ⟨eq,ne⟩,ha,hs,hb,ht,hx,hy⟩
      rw [eq,same]
    · exact False.elim (single ⟨n,_,_,_,_,b,a,t,s,.inl gt,hb,ht,ha,hs,hy,hx⟩)

variable {inv : Invocation} {files : Files} {args : List String} {j k : Command.Job}

theorem sameJob (h : HandsFor inv files args j) (g : HandsFor inv files args k) : j = k := by
  obtain ⟨_,_,one,_,_,_,_⟩ := h
  obtain ⟨_,_,two,_,_,_,_⟩ := g
  cases one.symm.trans two
  rfl

/-- The independent missing-use arm remains possible after strict selection. -/
def Missing (inv : Invocation) (files : Files) (args : List String) : Prop :=
  ∃ p : Selection, AsksSystemFor inv files args p ∧ ∃ a ∈ p.atoms, ∃ r ∈ a.data.relocs,
    p.options.machine.marker r.code = false ∧ p.plan.lacks (p.link.key a.file r.symbol) = true

variable {src : ScriptSource.State} {o : Options} {inputs : List Input} {c : Choosing}

/-- Fixing the command and its opening pins down every possible duplicate
witness, including witnesses that propose a different job or selection. -/
theorem clash_iff (hands : HandsFor inv files args j)
    (opened : (System.opened j : Snapshot _).run files = .ok (src,o,inputs))
    (covers : Covers o = true) (eager : o.lazy = false) (strict : o.multiple = false)
    (chosen : Request.choose {SystemLink.request o with multiple := true}
      (supplied o inputs) = .ok c) :
    ClashesFor inv files args ↔ (¬ ∃ owner, Owns (rows c) owner) ∨ Missing inv files args := by
  rw [owns_iff,Classical.not_not]
  constructor
  · intro h
    cases h with
    | twice other op _ _ _ sel twice =>
      cases sameJob hands other
      cases opened.symm.trans op
      cases chosen.symm.trans sel
      exact .inl twice
    | lazyTwice other op _ lazy_ _ _ =>
      cases sameJob hands other
      cases opened.symm.trans op
      cases eager.symm.trans lazy_
    | missing asks mem listed real lacks => exact .inr ⟨_,asks,_,mem,_,listed,real,lacks⟩
  · rintro (twice | ⟨_,asks,_,mem,_,listed,real,lacks⟩)
    · exact .twice hands opened covers eager strict chosen twice
    · exact .missing asks mem listed real lacks

/-- Strict GNU selection alone eliminates both duplicate constructors.
Neither a successful plan nor a final output is needed. -/
theorem strict_iff_missing (hands : HandsFor inv files args j)
    (opened : (System.opened j : Snapshot _).run files = .ok (src,o,inputs))
    (covers : Covers o = true) (eager : o.lazy = false) (strict : o.multiple = false)
    (chosen : (SystemLink.request o).choose (supplied o inputs) = .ok c) :
    ClashesFor inv files args ↔ Missing inv files args := by
  rw [clash_iff hands opened covers eager strict (Request.choose_allowing chosen)]
  simp only [Covers,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at covers
  have single : ¬ c.allowing.Twice :=
    Request.choose_single (c := c) chosen strict (Request.assigned_none (SystemLink.request o) covers.2) covers.1
  exact or_iff_right (not_not_intro ((owns_iff _).mpr single))

#print axioms strict_iff_missing
#print axioms owns_iff
#print axioms clash_iff
end LinkReference.Equivalence.DriverAuditRefusal
