import DriverExcusePair
import DriverGnuDomainExamples
import DriverStages

/-! The GNU PC32 command on any snapshot extending its two input files.
Only the inputs are fixed. The returned bytes can depend on the implementation
and its choice of layout. -/
namespace LinkReference.Equivalence.DriverNoExcuseAccept
open CoreLink (Files)
open DriverPositiveExample DriverAuditExcused
open DriverRouteEvidence.Witness (args)
open DriverGnuDomain (inv Domain)
open LinkRoutes (Calls Stores Faithful Threads Does table start)
open LinkSchedule (Returns)

variable {d : Files} {bald : Linker} {on : Files → List String → Prop}

/-- Discharge both reference premises on the very disk used by the implementation. -/
theorem mustLink (claim : SystemEquivalentIfFor inv on bald)
    (same : pair.Within d) (member : on d args) :
    ∃ out, bald d args = some out ∧ Shows PC.program out := by
  obtain ⟨ask,ref,clear⟩ := DriverExcusePair.onDisk same
  have accepted := (claim.accepts d args PC.program member ask
    (by rw [ref]; rfl)).resolve_right (clear _ ask)
  obtain ⟨out,answer⟩ := Option.isSome_iff_exists.mp accepted
  exact ⟨out,answer,(claim.agrees _ _ _ _ _ member ask ref answer).2⟩

/-- Unrelated files cannot change the raw domain checks on either object. -/
theorem member (same : pair.Within d) : Domain d args := by
  refine ⟨true,["a.o","b.o"],rfl,by decide,by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl
  · obtain ⟨known,read,_⟩ := same "a.o" rfl
    exact ⟨by decide +kernel,by decide +kernel,known,PC.first,read,DriverGnuDomain.caller⟩
  · obtain ⟨known,read,_⟩ := same "b.o" rfl
    exact ⟨by decide +kernel,by decide +kernel,known,LinkShared.second,read,DriverGnuDomain.callee⟩

theorem onDomain (claim : SystemEquivalentIfFor inv Domain bald) (same : pair.Within d) :
    ∃ out, bald d args = some out ∧ Shows PC.program out :=
  mustLink claim same (member same)

/-- The stage contracts force a successful trace. Its final state, the
pipeline and the externally visible result all give the same bytes. -/
theorem successfulRun {i : Between} {c : Calls i.types}
    {m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses)}
    {mix : Nat → List Stores → ByteArray}
    (gnu : m.invocation = inv) (same : pair.Within d) (here : m.on d args)
    (ok : Correct (driven c) m)
    (faith : ∀ fs argv, m.on fs argv → MeantFor m.invocation fs argv → Faithful c fs argv)
    (threads : Threads mix) (runs : DrivesFor c m.invocation mix m.on bald) :
    ∃ out calls s, bald d args = some out ∧ Shows PC.program out ∧
      (driven c).link d args = some out ∧ Returns table .link true calls ∧
      Does c mix d args (start c) calls s ∧ .foreign ∉ calls ∧ s.out = some out := by
  have claim := driver_system ok faith threads runs
  rw [gnu] at claim
  obtain ⟨out,answer,shows⟩ := mustLink claim same here
  have ask : AsksSystemFor m.invocation d args PC.program := by
    rw [gnu]
    exact (DriverExcusePair.onDisk same).1
  have asked := Exists.intro PC.program ask
  obtain ⟨r,calls,s,trace,does,clean,result⟩ := runs d args here (.inl asked)
  cases r with
  | false => rw [answer] at result; cases result
  | true =>
    exact ⟨out,calls,s,answer,shows,(drives_asked faith threads runs here ask).symm.trans answer,
      trace,does,clean asked,result.symm.trans answer⟩

/-- The reference realizes the contract even on the minimal snapshot. -/
theorem witnessed :
    ∃ out, referenceFor inv pair args = some out ∧ Shows PC.program out :=
  mustLink (reference_system_for inv) (fun _ h => ⟨h,rfl,rfl⟩) trivial

theorem cannotRefuse : ¬ SystemEquivalentIfFor inv Domain (fun _ _ => none) := by
  intro claim
  obtain ⟨_,bad,_⟩ := onDomain claim (d := PC.files) (fun _ _ => ⟨rfl,rfl,rfl⟩)
  cases bad

#print axioms mustLink
#print axioms onDomain
#print axioms successfulRun
#print axioms witnessed
#print axioms cannotRefuse
end LinkReference.Equivalence.DriverNoExcuseAccept
