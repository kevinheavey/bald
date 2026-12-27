import DriverParsedStateMir
import DriverGnuDomain

/-! The normal return slice of parse_options, from the words::start call.
Run driver_parsed_state_extract.py against a retained ELF args build.
The loaded name-style byte is the value observed at the relaxed load.
There is no claim that a racing writer leaves the stored byte in place. -/
namespace DriverParsedState
open Aeneas Aeneas.Std Result bald_args

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {σ : Type} [Foreign σ]

abbrev argv := LinkReference.Equivalence.DriverGnuDomain.argv

/-- The exact state handed to the driver. Even for a caller with a stale
cross-driver flag this write is mandatory. The other writes in the
quiet fragment restore the old values. -/
def resumed (s : State σ) : State σ :=
  { s with common.cross_driver_options := false }

def trace (loaded : UInt8) : List Effect :=
  [.keepNames [], .directories [], .ignoredArgs [], .style loaded (loaded &&& 253)]

structure Quiet (s : State σ) : Prop where
  requests : ∃ names, s.elf_link.reports = reports names
  warnings : s.common.args.no_warnings = false
  fatal : s.common.args.fatal_warnings = false
  starts : s.elf_layout.args.control.short_segment_starts.val = [none,none,none]
  exports : s.elf_dynamic.exports = alloc.vec.Vec.new _
  format : s.common.information.output_format = none
  metadata : s.elf_layout.args.package_metadata = none
  mode : bald_args_output_mode.OutputMode.lld s.common.mode = ok false

variable (calls : FrontCalls σ) (ops : Ops) (loaded : UInt8) {s : State σ}

/-- No requirement on existing diagnostic options, including a previously
enabled warning. The two inclusive OR writes also preserve them. -/
theorem reportWrites (names) (d : bald_args_elf.DiagnosticsArgs) :
    settleReports (reports names) d = d := by
  simp [settleReports,reports]

theorem settled (h : Quiet s) : frontWith calls s = some ([],.ok s) := by
  obtain ⟨names,eq⟩ := h.requests
  have unchanged : settleReports { reports names with traced := alloc.vec.Vec.new _ }
      s.diagnostics.args = s.diagnostics.args := reportWrites _ _
  simp only [frontWith,eq,h.warnings,h.fatal,unchanged]
  simp [reports,sections,h.starts,finishFront,h.exports]
  change { s with elf_link.reports := reports names, elf_dynamic.exports := alloc.vec.Vec.new _ } = s
  rw [← eq,← h.exports]

theorem style : store loaded false = loaded &&& 253 := by
  simp [store]

theorem noPackage (h : Quiet s) (log) :
    package ops.parse (resumed s) log = .continued log (resumed s) := by
  simp [package,resumed,h.mode,h.metadata]
  rw [← h.metadata]

/-- The error return precedes even the range check of the first slice. -/
theorem frontError {r : State σ → Option (List Bool × Except String (State σ))}
    {kept e} (failed : r s = some (kept,.error e)) (words read) :
    afterRead r ops .gnu false loaded words read s = .failed [.keepNames kept] e := by
  simp [afterRead,failed]

/-- The GNU package parser sees the taken text. Its residual and its
messages are retained even when the caller cannot return a state. -/
theorem packageError {text messages e} (log)
    (gnu : bald_args_output_mode.OutputMode.lld s.common.mode = ok false)
    (present : s.elf_layout.args.package_metadata = some text)
    (failed : ops.parse text false = (messages,.error e)) :
    package ops.parse s log = .failed (log ++ [.metadata text messages]) e := by
  simp [package,gnu,present,failed]

/-- The note loops inspect argv, including option operands. All backends
for the hash, ignored list, layout, exports and package parsing agree here. -/
theorem fast {strip paths} (first : ∀ p ∈ paths, p.toList.head?.any Char.isAlphanum = true)
    (h : Quiet s) :
    afterRead (frontWith calls) ops .gnu false loaded (argv strip paths)
      (argv strip paths).length s = .continued (trace loaded) (resumed s) := by
  obtain ⟨dirs_,ignored_⟩ := noNotes strip paths first
  have nameless : s.elf_link.reports.nameless = false := by
    obtain ⟨_,eq⟩ := h.requests
    rw [eq]; rfl
  change dirs (argv strip paths) = [] at dirs_
  change ignored (argv strip paths) = [] at ignored_
  simp [afterRead,settled calls h,dirs_,ignored_,nameless,h.format,style,
    show (Grammar.gnu == Grammar.gnu) = true from rfl]
  exact noPackage ops h _

/-- Both slices were the full UTF-8 line. The returned count and updated
ParseState are passed to the extracted MIR continuation directly. -/
def parse (calls : FrontCalls σ) (ops : Ops) (loaded : UInt8) (words : List String)
    (line : Slice Str) (initial : State σ) (before : bald_args_plain.words.Before (σ := σ)) :
    Result (Exit σ) := do
  let (n,t) ← bald_args_plain.words.start initial before line
  ok (afterRead (frontWith calls) ops .gnu false loaded words n.val t)

theorem continued {strip paths} (first : ∀ p ∈ paths, p.toList.head?.any Char.isAlphanum = true)
    {line : Slice Str} {initial before n}
    (ran : bald_args_plain.words.start initial before line = ok (n,s))
    (size : line.val.length = (argv strip paths).length)
    (full : n.val = line.val.length) (h : Quiet s) :
    parse calls ops loaded (argv strip paths) line initial before =
      ok (.continued (trace loaded) (resumed s)) := by
  rw [parse,ran,bind_ok]
  exact congrArg ok (by rw [full,size]; exact fast calls ops loaded first h)

#print axioms reportWrites
#print axioms settled
#print axioms style
#print axioms noPackage
#print axioms frontError
#print axioms packageError
#print axioms fast
#print axioms continued
end DriverParsedState
