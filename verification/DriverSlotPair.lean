import DriverLivePcWitness
import DriverSlotTransport
import DriverAuditExcused
import DriverRouteLast

/-! Scan obligations on the ld.bfd two-object PC32 link. The reference plan
is fixed. The implementation can return different slots and change bits. -/
namespace LinkReference.Equivalence.DriverSlotPair
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverPositiveExample.PC (program files bfd plans plan)
open DriverPCNumber.Examples (code pc32)
open DriverLivePcWitness (scanInput onlyUse)
open DriverRouteEvidence.Witness (args)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 100000000

/-- The nonempty request list is significant. PC32 asks the resolver
question, but adding that request allocates nothing for this definition. -/
theorem request :
    program.plan.relocation 0 ⟨0,code⟩ pc32 =
      .ok [.resolver (program.link.key 0 pc32.symbol)] ∧
    program.plan.add (.resolver (program.link.key 0 pc32.symbol)) = program.plan := by
  refine ⟨?_,by kernel_rfl⟩
  simp only [code,DriverPCNumber.Examples.src,DriverPCNumber.Examples.chosen,
    DriverPositiveExample.PC.program_is]
  cbv

/-- Reuse the whole scan used to build the image. Equality to the initial
plan includes the indices and loader actions as well as the GOT and PLT. -/
theorem scanned :
    Plan.scan program.options program.link program.atoms = .ok program.plan := by
  have empty : plan = program.plan := by kernel_rfl
  exact plans.trans (congrArg Except.ok empty)

theorem growth {extra : List Section} (ok : program.allows extra = true) :
    extra = [] ∧ program.grown extra = program := by
  have off : program.options.gc = false := by kernel_rfl
  simp only [Selection.allows,off,Bool.false_and,Bool.or_false,List.isEmpty_iff] at ok
  subst extra
  exact ⟨rfl,by kernel_rfl⟩

/-- ScanClaim.sound needs only inclusion in the original rows. Even an
incomplete kept mask cannot create new slot obligations. -/
theorem enough (s : Slots) (changes : Section → Nat → Bool) (kept : Section → Bool) :
    s.Enough scanInput changes kept := by
  have rows : DriverNoSlotPC.covers scanInput (fun _ => true) = true := by kernel_rfl
  intro a mem _ n lt
  apply DriverSlotTransport.transport _ (DriverNoSlotPC.enough s rows a mem rfl n lt)
  have use := onlyUse mem (Array.getElem?_eq_getElem lt)
  simp only [Prod.mk.injEq] at use
  rw [getElem!_pos (Slots.source scanInput a).relocs n lt,use.2.2.2]
  rfl

theorem accepted {extra : List Section} (ok : program.allows extra = true) :
    Slots.Accepted (program.grown extra) := by
  rw [(growth ok).2]
  exact ⟨_,scanned⟩

variable {σ τ υ : Type} {m : Meanings σ τ υ} {p : Selection}
  {extra : List Section} {kept : Section → Bool} {x : σ}

/-- Identify the selection from the invocation. No report about the
contents of knows or agreement with a model writer is required. -/
theorem sound (gnu : m.invocation = .driver "ld.bfd")
    (choice : Chose m files args p extra kept x) (t : τ) :
    (m.slots t).Enough (p.grown extra) (m.changes x) kept := by
  have asked := choice.linked.2.1
  rw [gnu] at asked
  have eq := DriverAuditExcused.uniqueSelection asked bfd.1
  subst p
  rw [(growth choice.allowed).1]
  exact enough _ _ _

/-- Keep the actual last-round slots, sections and addresses of the
driver replay, removing Exact.ready's separate Enough premise. -/
theorem ready {i : Between} {c : LinkRoutes.Calls i.types} {s y t f a}
    {meaning : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses)}
    (gnu : meaning.invocation = .driver "ld.bfd")
    (choice : Chose meaning files args p extra kept y)
    (run : DriverRouteLast.Exact c s y t f a) :
    Ready (driven c) meaning files args p extra kept y t (c.sections f,a) :=
  run.ready choice (sound gnu choice t)

#print axioms request
#print axioms scanned
#print axioms accepted
#print axioms enough
#print axioms sound
#print axioms ready
end LinkReference.Equivalence.DriverSlotPair
