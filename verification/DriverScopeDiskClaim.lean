import DriverScopeDiskMeaning

/-! Exact obligations for a candidate linker on this scope. The linker
may choose its own layout. No implementation is assumed to meet them. -/
namespace LinkReference.Equivalence.DriverScopeDisk
open CoreLink DriverGnuDomain DriverPositiveExample
open DriverUnifiedScope (InputKind classify)
open DriverRouteEvidence.Witness (args)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def Obligations (link : Linker) : Prop :=
  ∀ d k, Reads d k →
    match k with
    | .caller => ∃ out, link d args = some out ∧ Shows PC.program out
    | .repeated => link d args = none
    | .renamed => System.beyond MissingPair.inputs MissingPair.program = none → link d args = none

private theorem callerOf {d xs out} (h : Scope d xs) (ok : referenceFor inv d xs = some out) :
    Reads d .caller := by
  rw [referenceCases h] at ok
  apply (partition h _).mp
  cases eq : classify d <;> rw [eq] at ok <;> first | rfl | cases ok

/-- No output equality with the reference is needed. The renamed
case is constrained by the claim exactly when the exclusion check passes. -/
theorem obligations_iff (link : Linker) :
    SystemEquivalentIfFor inv Scope link ↔ Obligations link := by
  constructor
  · intro eqv d k r
    have h : Scope d args := ⟨rfl,k,r⟩
    have fact := casesOf h
    rw [r.kind] at fact
    cases k with
    | caller =>
      have ref : referenceFor inv d args = some PC.own := by rw [referenceCases h,r.kind]
      have ok := (eqv.accepts _ _ _ h fact.1 (by rw [ref]; rfl)).resolve_right PC.bfd.2.2
      cases ans : link d args with
      | none => rw [ans] at ok; cases ok
      | some out => exact ⟨out,rfl,(eqv.agrees _ _ _ _ _ h fact.1 ref ans).2⟩
    | repeated => exact eqv.refuses _ _ h fact.1
    | renamed =>
      intro within
      exact eqv.refuses _ _ h (.missing (fact.2.mpr within) MissingPair.rooted.atom
        MissingPair.rooted.reloc MissingPair.rooted.real MissingPair.lacks)
  · intro result
    constructor
    · intro d xs p h _ ok
      have cmd : xs = args := h.1
      subst xs
      cases ref : referenceFor inv d args with
      | none => rw [ref] at ok; cases ok
      | some out =>
        obtain ⟨_,ans,_⟩ := result _ _ (callerOf h ref)
        left; rw [ans]; rfl
    · intro d xs h clash
      obtain ⟨rfl,k,r⟩ := h
      have h : Scope d args := ⟨rfl,k,r⟩
      cases k with
      | caller =>
        have fact := casesOf h
        rw [r.kind] at fact
        exact (fact.2 clash).elim
      | repeated => exact result _ _ r
      | renamed => exact result _ _ r ((meant_iff h).mp (.inr clash) r.kind)
    · intro d xs p a b h ask ref ans
      have cmd : xs = args := h.1
      subst xs
      have r := callerOf h ref
      obtain ⟨out,success,shows⟩ := result _ _ r
      cases Option.some.inj (success.symm.trans ans)
      have pc := (original .caller).asks r PC.bfd.1
      obtain ⟨one,_,p1,_,_⟩ := ask
      obtain ⟨two,_,p2,_,_⟩ := pc
      cases DriverAuditRefusal.sameJob one two
      cases Except.ok.inj (p1.symm.trans p2)
      exact ⟨reference_shows ((original .caller).asks r PC.bfd.1) ref,shows⟩

#print axioms obligations_iff
end LinkReference.Equivalence.DriverScopeDisk
