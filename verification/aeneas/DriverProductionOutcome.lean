import DriverProductionOutcomeFinish
import DriverProductionOutcomeGate
import DriverProductionOutcomeIO
import DriverProductionOutcomePublish
import DriverProductionOutcomeRuntime
import DriverProductionOutcomeSetup

/-! From the selected static GNU ELF writer to its ordinary on-disk result.

The boundary is the handoff of CommittedOutputs in the native runtime.
The caller supplies one ordinary staged output at working, named path,
without artifact checks or publication callbacks. No auxiliary reports,
dependency file, redirect, suffix, cache, incremental link, rustc retention
or completion pipe. Calls return normally. The external facts left open
are the diagnostic count and the filesystem rename result.
Failure records the absence of a committed result. Filesystem effects
of arbitrary cleanup failures are outside this contract. -/
namespace DriverProductionOutcome
open LinkReference.Equivalence
open Publish (Disk)
open Aeneas.Std (U64)

noncomputable section

/-- Thread the operating system's result through Staging, the touched-file
iteration, OutputTransaction and complete_link. The candidate disk is an
effect of the publish event only. A veto never selects it. -/
def release (fs : Disk) (working path : String) (valid fatal : Bool) (count : U64)
    (renameOk : Bool) : Option Disk := do
  let candidate := Publish.publish fs working path renameOk
  let accepted ← Transaction.publish candidate.isSome
  let trace ← completion valid fatal count accepted
  guard (trace.contains .publish && trace.getLast? == some .success)
  candidate

theorem release_eq (fs : Disk) (working path : String) (valid fatal : Bool) (count : U64)
    (renameOk : Bool) :
    release fs working path valid fatal count renameOk =
      if valid && !(fatal && count != 0#u64) then Publish.publish fs working path renameOk
      else none := by
  simp only [release, Transaction.publish_eq, Option.bind_eq_bind, Option.bind_some, completion_eq]
  cases Publish.publish fs working path renameOk <;> cases valid <;>
    cases fatal && count != 0#u64 <;> rfl

/-- A successful release forces validation, no fatal warning veto,
and the move of precisely the selected bytes. -/
theorem published {fs out : Disk} {working path : String} {valid fatal renameOk : Bool}
    {count : U64} {b : ByteArray}
    (staged : fs working = some b) (fresh : fs path = none)
    (run : release fs working path valid fatal count renameOk = some out) :
    valid = true ∧ (fatal = false ∨ count = 0#u64) ∧ renameOk = true ∧
    out path = some b ∧ out working = none ∧
    ∀ p, p ≠ working → p ≠ path → out p = fs p := by
  rw [release_eq] at run
  split at run
  · rename_i h
    simp at h
    exact ⟨h.1, by cases f : fatal <;> simp_all, Publish.success staged fresh run⟩
  · contradiction

/-- Model the writer's one working file. Its bytes come from Stage.link,
never from the selected name or a supplied expected image. -/
def stage (fs : Disk) (working : String) (b : ByteArray) : Disk :=
  fun p => if p = working then some b else fs p

def deliver (fs : Disk) (working path : String) (valid fatal : Bool) (count : U64)
    (renameOk : Bool) (result : Option ByteArray) : Option Disk :=
  result.bind fun b => release (stage fs working b) working path valid fatal count renameOk

theorem failed (fs : Disk) (working path : String) (valid fatal : Bool) (count : U64)
    (renameOk : Bool) (result : Option ByteArray)
    (bad : result = none ∨ valid = false ∨ (fatal = true ∧ count ≠ 0#u64) ∨ renameOk = false) :
    deliver fs working path valid fatal count renameOk result = none := by
  cases result with
  | none => rfl
  | some b =>
    simp only [deliver, Option.bind_some, release_eq]
    rcases bad with h | h | ⟨f,h⟩ | h
    · contradiction
    · simp [h]
    · simp [f,h]
    · simp [h,Publish.failed]

/-- Native success at the commit boundary. Without a cache session the
check function cannot run. The two disk values are the writer's staged
state and the rename effect, never an assumed final file. -/
def run (fs : Disk) (working path : String) (fatal : Bool) (count : U64)
    (renameOk : Bool) (result : Option ByteArray) : Option Disk := do
  guard (!(← protection))
  let valid ← validate (none : Option Empty) (Empty.elim : Empty → Option Empty)
  let b ← result
  let disk := release (stage fs working b) working path valid fatal count renameOk
  guard (← Runtime.accepted disk.isSome)
  disk

theorem run_eq (fs : Disk) (working path : String) (fatal : Bool) (count : U64)
    (renameOk : Bool) (result : Option ByteArray) :
    run fs working path fatal count renameOk result =
      deliver fs working path true fatal count renameOk result := by
  cases result with
  | none => simp [run, unguarded, noCache, deliver, guard]
  | some b =>
    simp only [run, unguarded, noCache, Option.bind_eq_bind, Option.bind_some,
      Runtime.accepted_eq, deliver]
    cases release (stage fs working b) working path true fatal count renameOk <;> rfl

theorem refused (fs : Disk) (working path : String) (fatal : Bool) (count : U64)
    (renameOk : Bool) (result : Option ByteArray)
    (bad : result = none ∨ (fatal = true ∧ count ≠ 0#u64) ∨ renameOk = false) :
    run fs working path fatal count renameOk result = none := by
  rw [run_eq]
  exact failed _ _ _ _ _ _ _ _ (bad.imp_right Or.inr)

/-- Inversion for any backend result, with no writer success, warning
policy or successful system call premise. In particular neither failing
to write nor losing the rename can produce a committed output. -/
theorem successful {fs out : Disk} {working path : String} {fatal renameOk : Bool}
    {count : U64} {result : Option ByteArray}
    (distinct : path ≠ working) (fresh : fs path = none)
    (done : run fs working path fatal count renameOk result = some out) :
    result.isSome ∧ out path = result ∧ out working = none ∧ renameOk = true ∧
    (fatal = false ∨ count = 0#u64) ∧
    ∀ p, p ≠ working → p ≠ path → out p = fs p := by
  rw [run_eq] at done
  cases result with
  | none => contradiction
  | some b =>
    simp only [deliver, Option.bind_some] at done
    obtain ⟨_,quiet,ok,shown,gone,frame⟩ := published
      (fs := stage fs working b) (working := working) (path := path) (b := b)
      (by simp [stage]) (by simp [stage,distinct,fresh]) done
    refine ⟨rfl,shown,gone,ok,quiet,?_⟩
    intro p hw hp
    rw [frame p hw hp]
    simp [stage,hw]

variable {i : Between} (c : LinkRoutes.Calls i.types) (options : i.Settings → LinkFinish.Options)
local notation "driver" => route c options

/-- Use BaldStage.Settings.finish for options and the selected named
output for path. No hypothesis about completion, identification, header
readback or even the existence of a valid executable is needed. -/
theorem link {files args x t l b}
    (chosen : (driven driver).select files args = some x)
    (scanned : (driven driver).scan x = some t)
    (placed : (driven driver).place x t = some l)
    (off : (options x.settings).buildId = none)
    (written : (driven driver).write x t l = some b)
    {fs : Disk} {working path : String}
    (distinct : path ≠ working) (fresh : fs path = none)
    {fatal : Bool} {count : U64} (quiet : fatal = false ∨ count = 0#u64) :
    (driven driver).finish x l b = some b ∧
    LinkRoutes.Stage.link driver files args = some b ∧
    ∃ out, run fs working path fatal count true
      (LinkRoutes.Stage.link driver files args) = some out ∧
      out path = some b ∧ out working = none ∧
      (∀ other, other ≠ working → other ≠ path → out other = fs other) ∧
      ∀ bytes, out path = some bytes → LinkFinish.Extends b bytes := by
  have raw := (lastCall c options chosen scanned placed off).trans written
  obtain ⟨out,ran,shown,gone,other⟩ := Publish.installed
    (fs := stage fs working b) (working := working) (path := path) (b := b)
    (by simp [stage]) (by simp [stage,distinct,fresh])
  refine ⟨(disabled c options x off l b).2.1,raw,out,?_,shown,gone,?_,?_⟩
  · rw [run_eq,raw]
    rcases quiet with h | h <;> simp [deliver,release_eq,h,ran]
  · intro p hw hp
    rw [other p hw hp]
    simp [stage,hw]
  · intro bytes h
    exact .inl (Option.some.inj (h.symm.trans shown))

/-- At the command interface the destination and fatal-warning flag
are projections of the same selected settings. This is an exact criterion
even when the backend has no output. The forward direction requires no
promise about the warning count, rename or writer. -/
theorem criterion (named : i.Settings → String) (fatal : i.Settings → Bool)
    {files args x t l}
    (chosen : (driven driver).select files args = some x)
    (scanned : (driven driver).scan x = some t)
    (placed : (driven driver).place x t = some l)
    (off : (options x.settings).buildId = none)
    {fs : Disk} {working : String}
    (distinct : named x.settings ≠ working) (fresh : fs (named x.settings) = none)
    (count : U64) (renameOk : Bool) :
    let actual := run fs working (named x.settings) (fatal x.settings) count renameOk
      (LinkRoutes.Stage.link driver files args)
    (∀ out, actual = some out → out (named x.settings) = (driven driver).write x t l) ∧
    (actual.isSome ↔ ((driven driver).write x t l).isSome ∧
      (fatal x.settings = false ∨ count = 0#u64) ∧ renameOk = true) := by
  intro actual
  have last := lastCall c options chosen scanned placed off
  constructor
  · intro out done
    exact (successful distinct fresh done).2.1.trans last
  constructor
  · intro ok
    obtain ⟨out,done⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨someResult,_,_,renamed,quiet,_⟩ := successful distinct fresh done
    exact ⟨last ▸ someResult,quiet,renamed⟩
  · rintro ⟨written,quiet,rfl⟩
    obtain ⟨b,w⟩ := Option.isSome_iff_exists.mp written
    obtain ⟨_,_,out,done,_⟩ := link c options chosen scanned placed off w distinct fresh quiet
    exact Option.isSome_iff_exists.mpr ⟨out,done⟩

#print axioms criterion
#print axioms release_eq
#print axioms published
#print axioms failed
#print axioms run_eq
#print axioms refused
#print axioms successful
#print axioms link
end
end DriverProductionOutcome
