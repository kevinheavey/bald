import DriverAuditExcused
import DriverAuditExcusedNarrow

/-! Start at argv[0]. Keep the PC32 objects fixed while changing where
the selector occurs or what the nested response file contains. -/
namespace LinkReference.Equivalence.DriverAuditExcused
open CoreLink DriverPositiveExample
open DriverRouteEvidence.Witness (args stateOf)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def driver := Invocation.driver "bald"
def raw := ["--flavor","ld.bfd","@link"]
def options := "-static -s -z noexecstack -o out @objects"
def objects := "'a.o' \"b.o\""

def responses (outer inner : String) : Files where
  read path :=
    if path == "link" then some outer.toUTF8
    else if path == "objects" then some inner.toUTF8
    else PC.files.read path

def disk := responses options objects

theorem inputs (outer inner : String) : pair.Within (responses outer inner) := by
  intro path known
  simp [pair] at known
  rcases known with rfl | rfl <;> exact ⟨rfl,rfl,rfl⟩

theorem positive : AsksSystemFor driver disk raw PC.program ∧
    referenceFor driver disk raw = some PC.own ∧ ¬ Excused PC.program :=
  replay (inputs options objects) (by kernel_rfl) (by kernel_rfl)
    ((Invocation.matches_iff _ _ _).mpr (by kernel_rfl))

theorem noEscape {p} (ask : AsksSystemFor driver disk raw p) : ¬ Excused p := by
  rw [uniqueSelection ask positive.1]
  exact positive.2.2

/-- Acceptance and agreement must concern the same response-file invocation. -/
theorem mustLink {on bald} (claim : SystemEquivalentIfFor driver on bald) (member : on disk raw) :
    ∃ out, bald disk raw = some out ∧ Shows PC.program out := by
  obtain ⟨ask,ref,no⟩ := positive
  have ok := (claim.accepts disk raw PC.program member ask (by rw [ref]; rfl)).resolve_right no
  cases answer : bald disk raw with
  | none => rw [answer] at ok; cases ok
  | some out => exact ⟨out,rfl,(claim.agrees disk raw PC.program PC.own out member ask ref answer).2⟩

theorem witnessed : Shows PC.program PC.own := by
  obtain ⟨out,h,shows⟩ := mustLink (reference_system_for driver) trivial
  exact Option.some.inj (h.symm.trans positive.2.1) ▸ shows

theorem cannotRefuse : ¬ EquivalenceFor driver (fun _ _ => none) := by
  intro h
  obtain ⟨_,impossible,_⟩ := mustLink h trivial
  cases impossible

/-- Spelling the selector "gnu" still expands these words, but selects
LLD semantics. The GNU job cannot witness HandsFor via this parse. -/
theorem gnuSelector :
    (driver.expand ["--flavor","gnu","@link"] : Snapshot _).run disk = .ok args ∧
    ¬ driver.Matches ["--flavor","gnu","@link"] stateOf.job := by
  refine ⟨by kernel_rfl, ?_⟩
  rw [Invocation.matches_iff, show driver.agrees ["--flavor","gnu","@link"] stateOf.job = false from by kernel_rfl]
  decide

private theorem failed {d : Files} {argv : List String}
    (h : ((driver.interpret argv : Snapshot _).run d).toOption = none) :
    (∀ p, ¬ AsksSystemFor driver d argv p) ∧ referenceFor driver d argv = none := by
  cases parse : (driver.interpret argv : Snapshot _).run d with
  | ok s => rw [parse] at h; cases h
  | error e =>
    constructor
    · rintro _ ⟨⟨_,_,success,_,_,_,_⟩,_,_,_,_⟩
      rw [parse] at success
      cases success
    · unfold referenceFor Invocation.link
      rw [← LinkEvaluate.go_is, LinkEvaluate.go_bind, LinkEvaluate.go_is, parse]
      rfl

/-- Moving the leading pair inside @link leaves the same tokens after
expansion, too late to choose the GNU driver. -/
theorem lateSelector :
    let d := responses ("--flavor ld.bfd " ++ options) objects
    (driver.expand ["@link"] : Snapshot _).run d = .ok ("--flavor" :: "ld.bfd" :: args) ∧
    (∀ p, ¬ AsksSystemFor driver d ["@link"] p) ∧ referenceFor driver d ["@link"] = none :=
  ⟨by kernel_rfl, failed (by kernel_rfl)⟩

theorem cycle :
    (∀ p, ¬ AsksSystemFor driver (responses options "@objects") raw p) ∧
    referenceFor driver (responses options "@objects") raw = none :=
  failed (by kernel_rfl)

/-- An independent executable check on the bytes. The single ELF64 Rela
starts at 0xa8. Change the low bytes of r_type and r_sym in r_info,
then reparse the response files and run the reference on the same disk.
Keep these evaluations out of the proofs above. -/
def observe (code sym : UInt8) : Option (Bool × Nat) := do
  let input := (PC.first.set! 0xb0 code).set! 0xb4 sym
  let d := {disk with read := fun path => if path == "a.o" then some input else disk.read path}
  let s ← ((driver.interpret raw : Snapshot _).run d).toOption
  let p ← ((System.program s.job : Snapshot _).run d).toOption
  let out ← referenceFor driver d raw
  guard (valid input && !p.options.lazy && Relr.Elf.number out 16 2 == 2)
  return (narrow p,Relr.Elf.number out 4099 (if code == 2 then 4 else 2))

#guard observe 2 2 == some (false,1)
#guard observe 13 2 == some (true,1)
#guard observe 13 1 == some (false,65529)

#print axioms positive
#print axioms noEscape
#print axioms mustLink
#print axioms witnessed
#print axioms cannotRefuse
#print axioms gnuSelector
#print axioms lateSelector
#print axioms cycle
end LinkReference.Equivalence.DriverAuditExcused
