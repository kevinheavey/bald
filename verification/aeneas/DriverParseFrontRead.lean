import CommandComplete
import CommandDriver
import DriverStripParity
import DriverGnuDomainExamples

/-! Successful words::start on the PC pair. Both the actual argument slice
and a successful translated default are inhabited. Stop at ReadAll, before
settle_front or any projection of settings. -/
namespace DriverParseFrontRead
open Aeneas Aeneas.Std Result bald_args
open LinkReference.Command LinkReference.Equivalence
open DriverGnuDomain DriverStripParity CommandWords

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def before : bald_args_plain.words.Before (σ := Unit) :=
  ⟨none, none, none, ⟨false, alloc.vec.Vec.new _, 0#usize⟩, alloc.vec.Vec.new _, false, true⟩

theorem first : ∃ s, BaldStageCommand.First s before := by
  obtain ⟨s, fresh⟩ := CommandDriver.begins
  exact ⟨s, fresh, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem domain (strip : Bool) :
    Domain DriverPositiveExample.PC.files (argv strip ["a.o", "b.o"]) :=
  toggle (strip := true) (paths := ["a.o", "b.o"]) DriverGnuDomain.pc strip

def line (strip : Bool) : Slice Str :=
  Slice.from ((argv strip ["a.o", "b.o"]).map str) (by
    rw [List.length_map]
    have : (argv strip ["a.o", "b.o"]).length ≤ 8 := by cases strip <;> decide
    scalar_tac)

theorem words (strip : Bool) :
    (line strip).val = (argv strip ["a.o", "b.o"]).map str :=
  Slice.from_val _ _

theorem literal (strip : Bool) :
    (line strip).val = [toStr "-static"] ++ (if strip then [toStr "-s"] else []) ++
      [toStr "-z", toStr "noexecstack", toStr "-o", toStr "out", toStr "a.o", toStr "b.o"] := by
  rw [words]
  cases strip <;> simp only [argv, toStr_str, Bool.false_eq_true, ↓reduceIte,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil]

private theorem texts (raw : List String) (small : ∀ w ∈ raw, w.toByteArray.size ≤ U32.max) :
    List.Forall₂ Text (raw.map str) raw := by
  induction raw with
  | nil => exact .nil
  | cons w ws ih =>
    exact .cons (CommandRead.text_str (small w List.mem_cons_self))
      (ih fun x m => small x (List.mem_cons_of_mem _ m))

/-- Specialize the command reader only up to the full successful count.
The strip choice changes both the argv and the consumed length. -/
theorem read (strip : Bool) {input : Slice Str}
    (same : input.val = (argv strip ["a.o", "b.o"]).map str)
    {s} (start : BaldStageCommand.First s before) :
    ∃ b, BaldStageCommand.ReadAll input s before b := by
  let raw := argv strip ["a.o", "b.o"]
  let scanned : State := {state strip ["a.o", "b.o"] with job.fixed := false}
  have parsed : parse defaults raw = .ok scanned := by
    unfold raw scanned
    cases strip <;> kernel_rfl
  have plain : CommandComplete.Plain scanned := by
    constructor
    · change ∀ o ∈ history strip, o ∉ unshared
      cases strip <;> decide +kernel
    · change ∀ d ∈ ([] : List _), _
      simp
    · change "--compress-debug-sections=zstd" ∉ history strip
      cases strip <;> decide +kernel
  have noPlugin : plugins raw := by
    unfold plugins raw
    cases strip <;> decide +kernel
  have short : ∀ w ∈ raw, w.toByteArray.size + 64 < 2^31 := by
    unfold raw
    cases strip <;> decide +kernel
  have utf : List.Forall₂ Text input.val raw := by
    rw [same]
    apply texts
    intro w m
    rw [U32.max_eq]
    have := short w m
    omega
  have count : 2 * raw.length ≤ U32.max := by
    rw [U32.max_eq]
    unfold raw
    cases strip <;> decide
  have size : (raw.map fun w => 2 + w.utf8ByteSize).sum ≤ Usize.max := by
    apply Nat.le_trans (m := 64)
    · unfold raw
      cases strip <;> decide +kernel
    · scalar_tac
  obtain ⟨_, spell⟩ := CommandComplete.complete parsed plain (by decide) noPlugin short
  rw [CommandSpelled.same_line spell] at parsed
  obtain ⟨b, run, _⟩ := BaldStageCommand.command spell utf parsed
    (CommandClaim.spelled_short spell count size) start
  exact ⟨b, run⟩

theorem consume (strip : Bool) {input : Slice Str}
    (same : input.val = (argv strip ["a.o", "b.o"]).map str) :
    Domain DriverPositiveExample.PC.files (argv strip ["a.o", "b.o"]) ∧
      ∃ s b, BaldStageCommand.First s before ∧ BaldStageCommand.ReadAll input s before b := by
  obtain ⟨s, start⟩ := first
  obtain ⟨b, run⟩ := read strip same start
  exact ⟨domain strip, s, b, start, run⟩

theorem pc (strip : Bool) :
    ∃ s b, BaldStageCommand.First s before ∧ BaldStageCommand.ReadAll (line strip) s before b :=
  (consume strip (words strip)).2

#print axioms first
#print axioms domain
#print axioms words
#print axioms literal
#print axioms read
#print axioms consume
#print axioms pc

end DriverParseFrontRead
