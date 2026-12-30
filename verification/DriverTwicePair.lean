import DriverGnuDomainClash
import DriverAuditRefusal

/-! The stripped ld.bfd command in the raw GNU domain. Both paths supply
the same bytes, so even the two defining symbol numbers are equal. -/
namespace LinkReference.Equivalence.DriverTwicePair
open LinkReference CoreLink LinkEvaluate DriverGnuDomain DriverGnuDomain.Clash
open DriverRouteEvidence.Witness (args j1 o1)
open DriverDuplicateRegular (diagnostic Owns)
open SystemExample (b)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

theorem ordinary : o1.machine = .x86 ∧ o1.kind = .exec ∧ o1.alone = true ∧
    o1.lazy = false ∧ o1.multiple = false := by
  repeat' first | constructor | kernel_rfl

theorem retained : choice.files.toList = [a,b] ∧ choice.dropped.toList = [{},{}] := by
  rw [selected_is,dropped_is]
  exact ⟨rfl,rfl⟩

theorem pair_offers : (a.summary {}).offers.toList = [⟨"f",1,.regular false⟩] ∧
    (b.summary {}).offers.toList = [⟨"f",1,.regular false⟩] := by
  change (b.summary {}).offers.toList = _ ∧ _
  rw [offers_is]
  exact ⟨rfl,rfl⟩

theorem no_owner (owner : String → Option (Nat × Nat)) :
    ¬ Owns (DriverAuditRefusal.rows choice) owner := by
  unfold DriverAuditRefusal.rows
  rw [retained.1,retained.2]
  change ¬ Owns [(a.summary {}).offers,(b.summary {}).offers] owner
  intro owns
  have first := owns 0 (a.summary {}).offers rfl "f" 1 (by rw [← Array.mem_toList_iff,pair_offers.1]; simp)
  have next := owns 1 (b.summary {}).offers rfl "f" 1 (by rw [← Array.mem_toList_iff,pair_offers.2]; simp)
  cases first.symm.trans next

theorem twice : choice.Twice := by
  apply Classical.byContradiction
  intro single
  obtain ⟨owner,owns⟩ := (DriverAuditRefusal.owns_iff choice).mpr single
  exact no_owner owner owns

evaluated strictResult : CoreLink.Result SystemLink.Choosing :=
  (SystemLink.request o1).choose (SystemLink.supplied o1 inputs)

theorem strict : (SystemLink.request o1).choose (SystemLink.supplied o1 inputs) =
    .error diagnostic := by rw [strictResult_is]; rfl

-- The two definitions are not the same number.
evaluated tolerated : Bool := (SystemLink.request o1).harmless (SystemLink.supplied o1 inputs)

theorem settles : SystemLink.settleNames o1 inputs = .error diagnostic := by
  have gnu : o1.lazy = false := ordinary.2.2.2.1
  unfold SystemLink.settleNames
  rw [SystemLink.resolve_refuses (e := diagnostic) ?_ (by rw [gnu,ite_eq_right (by decide),tolerated_is]; rfl)]; rfl
  unfold SystemLink.attempt SystemLink.Resolved.run
  rw [gnu,ite_eq_right (by decide),strict]; rfl

theorem program_error : (System.program j1 : Snapshot _).run files = .error diagnostic := by
  have informs : System.informed j1 o1 inputs = .ok o1 := by
    unfold System.informed
    have d : (o1.lazy || j1.stacked) = true := by kernel_rfl
    have l : j1.finish.loadedOnly = false := by kernel_rfl
    simp only [d,l,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false]
    kernel_rfl
  rw [← go_is]
  unfold System.program
  simp only [go_bind,opened,ok_bind,go_lift,informs]
  change (SystemLink.settleNames o1 inputs).bind _ = _
  rw [settles]; rfl

theorem no_program (p : SystemLink.Meaning.Selection) : ¬ AsksSystemFor inv files args p := by
  rintro ⟨other,_,made,_,_⟩
  rw [← DriverAuditRefusal.sameJob hands other,program_error] at made
  cases made

theorem witness : Domain files args ∧ ClashesFor inv files args ∧
    referenceFor inv files args = none ∧ ¬ ∃ p, AsksSystemFor inv files args p :=
  ⟨member,clashes,reference_clashes_for clashes,fun ⟨p,h⟩ => no_program p h⟩

#print axioms twice
#print axioms program_error
#print axioms witness
end LinkReference.Equivalence.DriverTwicePair
