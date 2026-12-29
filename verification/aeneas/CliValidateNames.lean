import CliValidateCoff
import CliGnuKnown

/-! A table can reject a spelling that the driver still accepts as an
extension. The word before the first equals sign is the key, except
where a rule explicitly allows an attached argument without an equals. -/
open Aeneas Aeneas.Std Result CliText CliNumeric CliChoice.Extracted
namespace CliWidths.Check

attribute [local implicit_reducible] Str
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def common : List Str :=
  [toStr "--help-all", toStr "--help-hidden", toStr "--detach", toStr "-detach", toStr "--no-detach",
   toStr "-no-detach", toStr "--reproduce", toStr "--repro", toStr "-repro", toStr "--chroot",
   toStr "-chroot", toStr "--lto-adapter", toStr "--cache", toStr "--threads", toStr "--dependency-file",
   toStr "--no-fork", toStr "-no-fork", toStr "--fork", toStr "-fork", toStr "--stats", toStr "--time-trace",
   toStr "-stats", toStr "--perf", toStr "-perf", toStr "--quick-exit", toStr "-quick-exit",
   toStr "--no-quick-exit", toStr "-no-quick-exit", toStr "--no-threads", toStr "--incremental",
   toStr "--no-incremental", toStr "--incremental-full", toStr "--incremental-record", toStr "--lto-library",
   toStr "--lto-worker", toStr "--mmap-output-file", toStr "--no-mmap-output-file"]

def coff : List Str := [toStr "--verbose", toStr "--msvc-ltcg", toStr "--msvc-c2", toStr "--msvc-c2-bc26"]

def layout : List Str :=
  [toStr "--spare-program-headers", toStr "--section-order", toStr "--section-align",
   toStr "--physical-image-base", toStr "--filler", toStr "--reverse-sections", toStr "--separate-debug-file",
   toStr "--zero-to-bss", toStr "--discard-section", toStr "--no-discard-section",
   toStr "--relocatable-merge-sections", toStr "--print-dependencies", toStr "--print-symbol-counts",
   toStr "--android-memtag-mode", toStr "--android-memtag-heap", toStr "--no-android-memtag-heap",
   toStr "--android-memtag-stack", toStr "--no-android-memtag-stack"]

def begins (w key : Str) : Bool := (bytes key).isPrefixOf (bytes w)

def extra (d : Driver) (w : Str) : Bool :=
  let key := before w
  decide (key ∈ common) || begins key (toStr "--bald-") ||
    (decide (d = .Coff) &&
      (decide (key ∈ coff) || begins w (toStr "--lto-O") || compatibility (bytes w))) ||
    (decide (d = .Elf) && decide (key ∈ layout))

private theorem disj (x y : Bool) : (if x then true else y) = (x || y) := by cases x <;> rfl

theorem extensions (d : Driver) (w : Str) (h : AsciiEdges w) :
    extension d w = ok (extra d w) := by
  have general := lookup (before w) common
  have pe := lookup (before w) coff
  have elf := lookup (before w) layout
  simp only [common, listed] at general
  simp only [coff, listed] at pe
  simp only [layout, listed] at elf
  have cut (x : Str) : bald_args_spelling.scan.before_equals x = ok (before x) := first_equals x
  simp only [extension, cut,
    bind_ok, eqDriver, starts, link w h, core.str.traits.PartialEqStr.eq,
    decide_eq_true_eq, ← distribute, extra, begins, general, pe, elf]
  cases d <;> simp only [common, coff, layout, reduceCtorEq, ↓reduceIte, show decide False = false by rfl,
    show decide True = true by rfl,
    Bool.false_and, Bool.true_and, Bool.or_false, Bool.or_assoc, disj]

end CliWidths.Check
