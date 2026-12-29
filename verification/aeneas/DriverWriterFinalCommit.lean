import DriverWriterFinal
import DriverWriterFinalPost
import DriverNamedBytesCommit

/-! Ordinary fresh transaction, no cache, side outputs, callbacks or
--noinhibit-exec. The count is sampled after reports. Use the selected
command's destination and policy on the same disk as the two reads. -/
namespace LinkReference.Equivalence.DriverWriterFinal
open DriverNoIdEmit DriverProductionObserve DriverScopeJoin
open DriverProductionRoot (Front calls between)
open DriverFreshExits (argv)
open DriverFinishId.Production (pcFinish)
open LinkRoutes (Types Calls zeros)
open DriverProductionOutcome DriverProductionPublish Aeneas.Std
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {T : Types} {ε G P R D L α : Type}
  {r : Native T ε G P R D L} {u : Caller r} {front : Front T} {t : Calls T}
  {fs : CoreLink.Files} {options : T.Settings → LinkFinish.Options}
  {bytes : T.Settings → Nat → ByteArray} {a : R} {d : D}
  (e : Execution u front (tail t options bytes) fs)
  (pack : LinkFinish.Options → T.Settings) (project : ∀ f, options (pack f) = f)
  (cmd : front.command fs argv = some (pack pcFinish,paths))
  (bound : r.bind e.pop = .ok a) (ok : r.diagnose e.pop a = .ok d)
  (w : Before e a d α)

local notation "driver" => calls front (tail t options bytes)
local notation "settings" => r.settings e.g
local notation "placedAt" => (t.sections w.plan.frames,w.plan.addresses)

include project cmd bound ok in
/-- Invert success on the caller result. In addition to the named read
recover a schedule for the original jobs, including the skipped frame
worker. No external schedule or byte vector enters the statement. -/
theorem publication (named : T.Settings → String) (fatal : T.Settings → Bool)
    (flags : T.Settings → Flags) (ops : Effects)
    (finalBytes : (flags settings).finalAtWrite = true)
    (libraries : ((flags settings).inImplib || (flags settings).outImplib) = false)
    (native : (flags settings).plugin = false)
    {working : String} (distinct : named settings ≠ working)
    (fresh : fs.read (named settings) = none)
    (count : U64) (renameOk : Bool) :
    let actual := run fs.read working (named settings) (fatal settings) count renameOk
      (afterWrite (flags settings) ops (u.link fs argv))
    Observed driver fs argv {r with run := u.run, expanded := u.expanded fs} e.pop ∧
    (actual.isSome ↔ (fatal settings = false ∨ count = 0#u64) ∧ renameOk = true) ∧
    ∀ out, actual = some out →
      out (named settings) = (r.buffer w.native).toOption ∧
      out (named settings) = some w.jobs.image ∧ out working = none ∧
      (∀ p, p ≠ working → p ≠ named settings → out p = fs.read p) ∧
      ∃ ticks log, DriverAppliedJobs.applyJobs (queue w.jobs.one [] w.jobs.four w.jobs.five)
        (zeros w.jobs.size) ticks = some (log,w.jobs.image) := by
  intro actual
  obtain ⟨obs,caller,buf,link,chosen,scan,place,off,staticMode,written⟩ :=
    reached e pack project cmd bound ok w
  have same : route (i := between T) driver options = driver :=
    route_eq (front := front) (t := t) (options := options) (bytes := bytes) noId noId_eq
  have staged : actual = run fs.read working (named settings) (fatal settings) count renameOk
      (LinkRoutes.Stage.link (route (i := between T) driver options) fs argv) := by
    unfold actual Caller.link
    rw [unchanged finalBytes libraries native,caller,same,link]
  rw (occs := .pos [1]) [← same] at chosen scan place
  have gate := (criterion (i := between T) driver options named fatal
    (x := selected e a) (t := w.plan.slots) (l := placedAt) (files := fs) (args := argv)
    chosen scan place off (fs := fs.read) distinct fresh count renameOk).2
  rw [same] at gate
  rw [written,buf] at gate
  refine ⟨obs,?_,?_⟩
  · rw [staged,same]
    exact gate.trans (and_iff_right rfl)
  intro out done
  rw [staged] at done
  obtain ⟨_,_,gone,frame,read,b,one,fr,ts,hs,found,calls',exec,_⟩ :=
    DriverNamedBytes.commit (i := between T) driver options named fatal
      (x := selected e a) (t := w.plan.slots) (l := placedAt) (files := fs) (args := argv)
      chosen scan place off staticMode distinct fresh done
  rw [same] at read
  have atName := read.trans written
  rw [buf] at atName
  refine ⟨read.trans written,atName,gone,frame,?_⟩
  have image : b = w.jobs.image := Option.some.inj (found.symm.trans atName)
  have size : b.size = w.jobs.size := Option.some.inj (calls'.size.symm.trans w.jobs.extent)
  have inputs := Option.some.inj (calls'.contents.symm.trans w.jobs.contents)
  have frames := (Option.some.inj (calls'.unwind.symm.trans w.jobs.unwind)).trans w.noFrames
  have tables := Option.some.inj (calls'.symbols.symm.trans w.jobs.tables)
  have headers := Option.some.inj (calls'.front.symm.trans w.jobs.headers)
  rw [size,image,inputs,frames,tables,headers] at exec
  exact exec

include project cmd bound ok in
/-- The stripped command has a nonfatal policy. Only agreement of the
two setting projections at the packed command is needed. In particular
the diagnostic count can be nonzero and the rename can still fail. -/
theorem pilot (named : T.Settings → String) (fatal : T.Settings → Bool)
    (destination : named (pack pcFinish) = (DriverStripParity.state true paths).job.output)
    (policy : fatal (pack pcFinish) = (DriverStripParity.state true paths).job.loading.missing.fatal)
    (flags : T.Settings → Flags) (ops : Effects)
    (finalBytes : (flags settings).finalAtWrite = true)
    (libraries : ((flags settings).inImplib || (flags settings).outImplib) = false)
    (native : (flags settings).plugin = false)
    {working : String} (distinct : "out" ≠ working) (fresh : fs.read "out" = none)
    (count : U64) (renameOk : Bool) :
    let actual := run fs.read working (named settings) (fatal settings) count renameOk
      (afterWrite (flags settings) ops (u.link fs argv))
    Observed driver fs argv {r with run := u.run, expanded := u.expanded fs} e.pop ∧
    (actual.isSome ↔ renameOk = true) ∧
    ∀ out, actual = some out →
      out "out" = (r.buffer w.native).toOption ∧ out "out" = some w.jobs.image ∧
      out working = none := by
  have packed : settings = pack pcFinish := congrArg Prod.fst (Option.some.inj (e.cmd.symm.trans cmd))
  have pathEq : named settings = "out" := (congrArg named packed).trans destination
  have quiet : fatal settings = false := (congrArg fatal packed).trans policy
  obtain ⟨obs,gate,read⟩ := publication e pack project cmd bound ok w named fatal flags ops
    finalBytes libraries native (working := working) (by rwa [pathEq]) (by rwa [pathEq]) count renameOk
  refine ⟨obs,gate.trans (and_iff_right (.inl quiet)),?_⟩
  intro out done
  obtain ⟨buffer,image,gone,_⟩ := read out done
  rw [pathEq] at buffer image
  exact ⟨buffer,image,gone⟩

#print axioms pilot
#print axioms publication
end LinkReference.Equivalence.DriverWriterFinal
