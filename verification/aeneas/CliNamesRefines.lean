import CliGateRefines
import CliReservedRefines
import CliSource

/-! Check exactly which byte prefix introduces a joined emulation and
which GNU CPU names take priority. Long options preempt a joined
selector even when they take a value after '='. -/
open Aeneas Aeneas.Std Result bald_driver_options
open CliDriver CliDriver.Extracted CliNumeric
namespace CliChoice.Extracted
attribute [local implicit_reducible] Str
set_option maxHeartbeats 1600000

def cpuNames : List Str :=
  [toStr "-m486", toStr "-mips1", toStr "-mips2", toStr "-mips3", toStr "-mips4", toStr "-mips5",
   toStr "-mips32", toStr "-mips32r2", toStr "-mips32r3", toStr "-mips32r5", toStr "-mips32r6",
   toStr "-mips64", toStr "-mips64r2", toStr "-mips64r3", toStr "-mips64r5", toStr "-mips64r6"]

private theorem nextGroup {p : Prop} [Decidable p]
    (x y : Result Bool) (f : Bool → Result Bool) :
    Aeneas.Std.bind (if p then x else y) f = (if p then Aeneas.Std.bind x f else Aeneas.Std.bind y f) := by
  split <;> rfl

theorem cpu (w : Str) : scan.gnu_cpu_hint w = ok (decide (w ∈ cpuNames)) := by
  rw [← lookup]
  simp only [scan.gnu_cpu_hint, bald_driver_options.bald_args_spelling.scan.gnu_cpu_hint,
    core.str.traits.PartialEqStr.eq, bind_ok, decide_eq_true_eq, cpuNames, listed, distribute,
    nextGroup, Bool.false_eq_true, ↓reduceIte]

def names : Names Str where
  separate := toStr "-m"
  joined w := if startsM w && !reserved w then some (stripM w) else none
  cpu w := decide (w ∈ cpuNames)

theorem joined (w : Str) (valid : AsciiEdges w) :
    bald_driver_options.bald_args_spelling.scan.joined_emulation w = ok (names.joined w) := by
  unfold bald_driver_options.bald_args_spelling.scan.joined_emulation
  match h : Slice.val w with
  | [] | [_] => simp [names, startsM, stripM, core.str.Str.as_bytes, h, UScalar.le_equiv]
  | a :: b :: bs =>
    simp [names, startsM, stripM, core.str.Str.as_bytes, h, UScalar.le_equiv, Slice.index_usize]
    split
    · split
      · have cut := valid 1 109#u8 (by simp [h]; rfl) (by decide)
        have first := valid 0 45#u8 (by simp [h]; rfl) (by decide)
        simp [exclusions w first, core.str.Str.split_at, cut]
        cases reserved w <;> simp
        exact ⟨rfl, rfl, fun bad => (bad rfl rfl).elim⟩
      · rename_i h
        have miss : b ≠ 109#u8 := h
        simp [miss]
    · rename_i h
      have miss : a ≠ 45#u8 := h
      simp [miss]

theorem attached {w v : Str} (mem : v ∈ names.joined w) : startsM w ∧ v = stripM w := by
  simp [names] at mem
  exact ⟨mem.1, mem.2.2.symm⟩

theorem suffix {w v : Str} (valid : AsciiEdges w) (mem : v ∈ names.joined w) : AsciiEdges v := by
  rw [(attached mem).2]
  exact strip_edges valid

end CliChoice.Extracted
