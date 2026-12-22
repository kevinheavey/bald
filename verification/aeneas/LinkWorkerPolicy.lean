import LinkWorkerContext
import GlobalRecordPolicy

/-! Specialize the compiled selector to a fresh static x86-64 image.
The request supplies script presence. The extra options affect record
emission and provenance, including a fresh link that saves state. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open LinkReference.Batch GlobalRecords.Mode
namespace LinkReference.Worker
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

structure Recording where
  strip : Bool := false
  incremental : Bool := false
  relocs : Bool := false
  versionScript : Bool := false

def Recording.settings (e : Recording) (r : Request) : Settings :=
  { strip := e.strip, incremental := e.incremental, relocs := e.relocs
    riscv := false, loongarch := false, shared := false, pie := false
    script := r.options.script.isSome, versionScript := e.versionScript
    dynamic := false, moving := false }

def Recording.callback (e : Recording) (r : Request) (count : Nat) : Resolver :=
  if e.strip then .quiet
  else if !(e.incremental || e.relocs) &&
      (!(r.options.script.isSome || e.versionScript) || decide (262144 ≤ count)) then .fast false
  else .general

def selectMode (seed : GlobalValue.Base) : Resolver → GlobalValue.Mode
  | .fast _ => .fast seed
  | .quiet | .general => .general

def Recording.mode (e : Recording) (seed : GlobalValue.Base) (r : Request) (j : Job) :=
  selectMode seed (e.callback r (spellings r j).dedup.length)

def launch (e : Recording) (seed : GlobalValue.Base) (r : Request) (count : Nat)
    (threads : Std.Usize) : Result (GlobalValue.Mode × Std.Usize) :=
  match GlobalRecords.Mode.run (e.settings r) count threads.val with
  | none => fail .panic
  | some plan =>
    if h : plan.requested < 2 ^ UScalarTy.Usize.numBits then
      ok (selectMode seed plan.resolver,Std.Usize.ofNatCore plan.requested h)
    else fail .panic

theorem selected (e : Recording) (r : Request) (n : Nat) {threads : Std.Usize}
    (workers : 0 < threads.val) :
    GlobalRecords.Mode.run (e.settings r) n threads.val = some ⟨e.callback r n,1⟩ := by
  rw [chosen _ _ _ workers]
  simp [result,Recording.settings,Recording.callback,meets]

theorem launched (e : Recording) (seed : GlobalValue.Base) (r : Request) (j : Job)
    {n : Nat} (count : n = (spellings r j).dedup.length)
    {threads : Std.Usize} (workers : 0 < threads.val) :
    launch e seed r n threads = ok (e.mode seed r j,1#usize) := by
  have small : 1 < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  simp only [launch,selected _ _ _ workers,count,dite_eq_left small]
  rfl

theorem oneRun : configure 1#usize = ok ⟨1024,64⟩ := by
  rw [(configured _).1]; rfl

theorem default_fast {r : Request} (plain : r.options.script = none)
    (seed : GlobalValue.Base) (j : Job) :
    Recording.mode {} seed r j = .fast seed := by
  simp [Recording.mode,Recording.callback,plain,selectMode]

end LinkReference.Worker
