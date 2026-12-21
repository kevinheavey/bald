import CliThreadRun

/-! For ELF LLD, both joined and separate counts use the same diagnostic
slot. The pending errors may already include errors from other options.
Formatting the error from the original operand stays a parameter. -/
open Aeneas Aeneas.Std Result CliMode
open bald_args_parser bald_args_parser.bald_args_last_wins bald_args_threads
open CliDeferred.Extracted

namespace CliThreads

structure CountWord where
  arg : Str
  value : Str
  form : arg = toStr "--threads" ∨ attached arg value
  edges : CliNumeric.AsciiEdges value

abbrev key := toStr "threads"

theorem destinationOf (w : CountWord) :
    destination ⟨w.arg, CliSlot.eligible (.Elf false) w.arg⟩ = some key := by
  change (CliSlot.eligible (.Elf false) w.arg).bind (CliSlot.lookup w.arg) = some key
  rcases w.form with h | h
  · rw [h]
    decide +kernel
  · exact attachedSlot _ _ h

variable {σ : Type} [Payload σ]
variable (cap : Std.Usize) (format : Str → anyhow.Error)

def failure : core.result.Result Unit Str → Option anyhow.Error
  | .Ok _ => none
  | .Err s => some (format s)

def changeCount (old : Selection) (w : CountWord) :=
  update old (setting cap .ElfLld (.Count w.value))

def write (q : Deferred) (old : Selection) (w : CountWord) :
    Result (core.result.Result Unit anyhow.Error × Selection × Deferred) := do
  let grammar ← CliSlot.choose (.Elf false) w.arg
  let (answer, state) ← Threads.apply cap old (.Count w.value) .ElfLld
  let (status, pending) ← visit q (⟨w.arg, grammar⟩, failure format answer)
  ok (status, state, pending)

theorem one (q : Deferred) (old : Selection) (w : CountWord) (room : q.val.length < Std.Usize.max) :
    ∃ r, write cap format q old w = ok (.Ok (), (changeCount cap old w).2, r) ∧
      r.val = CliDeferred.update q.val (.Last key, failure format (changeCount cap old w).1) := by
  let event : Event anyhow.Error :=
    (⟨w.arg, CliSlot.eligible (.Elf false) w.arg⟩, failure format (changeCount cap old w).1)
  obtain ⟨r, call, e⟩ := visit_eq q event key (destinationOf w) room
  refine ⟨r, ?_, e⟩
  unfold event at call
  have set : Threads.apply cap old (.Count w.value) .ElfLld = ok (changeCount cap old w) :=
    apply_eq _ _ _ (.Count w.value) w.edges
  simp only [write, CliSlot.selected, bind_ok, set]
  cases h : changeCount cap old w with
  | mk a s =>
    rw [h] at call
    simp [call]

end CliThreads
