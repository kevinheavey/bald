import DriverQuietReportsBodies
import DriverQuietReportsRoute

/-! Discharge the three report observations in DriverEagerPopulation.Ordinary.
driver_quiet_reports.py checks the caller captures, forwarding, slice bounds
and normal continuations on the same tree. Selection is an input at that cut.
The map, provenance, backref and trace range guards remain in prepareLoaded.
Here the unused path contents and entry bytes are projected to presence. -/
namespace DriverQuietReports
open Mir DriverEagerPopulation

structure Flags where
  trace : UInt8 := 0
  whyExtract : Option String := none
  archiveStats : Option String := none
  countSymbols : Bool := false
  entry : Option String := none
  traceSymbols : List String := []
  timerPrint : Bool := false
  timerTrace : Bool := false

structure Quiet (f : Flags) : Prop where
  trace : f.trace = 0
  why : f.whyExtract = none
  stats : f.archiveStats = none
  count : f.countSymbols = false
  symbols : f.traceSymbols = []
  print : f.timerPrint = false
  timer : f.timerTrace = false

/-- Option::filter in the captured job. When present, its predicate sees
the same why_extract field that is forwarded to write_extraction_reports.
That function's returning path needs no entry binding at all. -/
def filterEntry (f : Flags) : Option (Option String × List String) := do
  match f.entry with
  | none => return (none, [])
  | some e =>
    let (.bit keep, log) ← entryTest f.whyExtract.isSome | none
    return (if keep then some e else none, log)

def job (f : Flags) : Answer := do
  let (_, prefixLog) ← filterEntry f
  let (v, calls) ← writeExtractionReports f.trace f.whyExtract.isSome f.archiveStats.isSome f.countSymbols
  return (v, prefixLog ++ "bald_elf_reports::write_extraction_reports" :: calls)

def timed (f : Flags) : Answer := do
  let (.okCounts counts, calls) ← exclude f.timerPrint f.timerTrace (job f) | none
  let (.unit, after) ← phase f.timerPrint f.timerTrace | none
  return (.okCounts counts, calls ++ "bald_timing::Timer::phase" :: after)

def reportLog (entry : Option String) :=
  [enabledCall, invoke] ++ (if entry.isSome then [isSomeCall] else []) ++
    ["bald_elf_reports::write_extraction_reports", isSomeCall, newVec,
     "bald_timing::Timer::phase", enabledCall]

theorem quiet_job {f : Flags} (h : Quiet f) :
    timed f = some (.okCounts [], reportLog f.entry) := by
  unfold timed job filterEntry
  rw [h.trace, h.why, h.stats, h.count, h.print, h.timer, exclude_once, phase_off]
  cases f.entry <;> rw [show (none : Option String).isSome = false from rfl, empty_counts]
  · rfl
  · rw [entry_off]
    rfl

variable {α : Type}

/-- Replace just the three callee observations in the checked caller.
The slice arguments and why records are arbitrary. The ULLBC runs bind
only the role of each slice because none of these paths reads an element. -/
def routed (f : Flags) (c : Calls α) : Calls α :=
  { c with
    writeExtractionReports := fun _ _ => do
      let (.okCounts counts, _) ← timed f | none
      return counts
    commandLineOK := match commandLine f.traceSymbols c.lld with
      | some (.okUnit, _) => true
      | _ => false
    traceReturns := fun _ _ => match report f.traceSymbols with
      | some (.unit, _) => true
      | _ => false }

theorem returns {f : Flags} (h : Quiet f) (c : Calls α) (gnu : c.lld = false)
    (xs : List α) (live : List Bool) (why : List Nat) :
    (routed f c).writeExtractionReports live why = some [] ∧
    (routed f c).commandLineOK = true ∧
    (routed f c).traceReturns xs live = true := by
  simp only [routed, quiet_job h, gnu, command_gnu, h.symbols, report_empty]
  exact ⟨rfl, trivial, trivial⟩

/-- The remaining caller conditions are exactly the unrelated fields of
Ordinary plus the successful select. No premise about any report result. -/
theorem ordinary {f : Flags} (h : Quiet f) (c : Calls α) (xs : List α) (why : List Nat)
    (fits : xs.length < 2^64) (missing : c.retained = false)
    (serial : c.gcPipeline = false) (gc : c.gcBackrefs = false)
    (plan : c.closure = false) (diagnostics : c.backrefs = false)
    (history : c.provenance = none) (mapOff : c.mapEnabled = false)
    (range : c.traceInputs = none) (gnu : c.lld = false)
    (native : c.lto = false) (newRun : c.replayed = false)
    (disabled : c.cacheEnabled = false) (patterns : c.globs = false)
    (frontiers : c.crossRef = false)
    (sel : c.select xs = some { live := allLive xs, whyRecords := why }) :
    Ordinary (routed f c) xs := by
  obtain ⟨counts, cmd, trace⟩ := returns h c gnu xs (allLive xs) why
  exact ⟨fits, missing, serial, gc, plan, diagnostics, history, mapOff, range,
    gnu, native, newRun, disabled, patterns, frontiers, ⟨why, [], sel, counts⟩, cmd, trace⟩

/-- The actual subterm of prepareLoaded between the backref check and
the order test. Both slices succeed on the full range. No archive counts
or archive member rendering are produced, even with why records. -/
theorem caller_returns {f : Flags} (h : Quiet f) (c : Calls α) (xs : List α)
    (s : Selection) (fits : xs.length < 2^64) (length : s.live.length = xs.length)
    (diagnostics : c.backrefs = false) (history : c.provenance = none)
    (mapOff : c.mapEnabled = false) (range : c.traceInputs = none) (gnu : c.lld = false) :
    reportCut (routed f c) xs s = some ([], none) := by
  have wrap := Nat.mod_eq_of_lt fits
  simp [*, reportCut, guard, routed, quiet_job h, command_gnu, h.symbols, report_empty]

#print axioms caller_returns
#print axioms quiet_job
#print axioms returns
#print axioms ordinary
end DriverQuietReports
