import CliNumericRefines

/-! The shared startup vocabulary precedes the driver-specific tables.
The same head can require a value in LLVM mode but accept an optional
number in GNU mode. Falling through differs from claiming zero operands. -/
open Aeneas Aeneas.Std Result bald_args_spelling.scan
namespace CliCommon.Extracted

def catalogue (optional : Bool) : List (Str × Option CommonOperand) :=
  [(toStr "--no-fork", some .Flag), (toStr "-no-fork", some .Flag),
   (toStr "--fork", some .Flag), (toStr "-fork", some .Flag),
   (toStr "--incremental", some .Flag), (toStr "--no-incremental", some .Flag),
   (toStr "--incremental-full", some .Flag), (toStr "--incremental-record", some .Flag),
   (toStr "--stats", some .Flag), (toStr "-stats", some .Flag),
   (toStr "--perf", some .Flag), (toStr "-perf", some .Flag),
   (toStr "--detach", some .Flag), (toStr "-detach", some .Flag),
   (toStr "--no-detach", some .Flag), (toStr "-no-detach", some .Flag),
   (toStr "--quick-exit", some .Flag), (toStr "-quick-exit", some .Flag),
   (toStr "--no-quick-exit", some .Flag), (toStr "-no-quick-exit", some .Flag),
   (toStr "--no-threads", some .Flag), (toStr "--mmap-output-file", some .Flag),
   (toStr "--no-mmap-output-file", some .Flag), (toStr "--lto-worker", some .Flag),
   (toStr "--help-all", some .Flag), (toStr "--help-hidden", some .Flag),
   (toStr "--threads", if optional then some .Threads else some .Required),
   (toStr "-threads", if optional then some .Threads else none),
   (toStr "-G", if optional then some .G else none),
   (toStr "--cache", some .Required), (toStr "--chroot", some .Required),
   (toStr "-chroot", some .Required), (toStr "--lto-adapter", some .Required),
   (toStr "--lto-library", some .Required), (toStr "--rsp-quoting", some .Required),
   (toStr "-rsp-quoting", some .Required), (toStr "--dependency-file", some .Required),
   (toStr "--reproduce", some .Required), (toStr "--filler", some .Required),
   (toStr "--discard-section", some .Required), (toStr "--no-discard-section", some .Required),
   (toStr "--physical-image-base", some .Required), (toStr "--section-align", some .Required),
   (toStr "--section-order", some .Required), (toStr "--print-symbol-counts", some .Required),
   (toStr "--flavor", some .Required), (toStr "-flavor", some .Required)]

def lookup (w : Str) : List (Str × Option CommonOperand) → Option CommonOperand
  | [] => none
  | (key, tag) :: entries => if w = key then tag else lookup w entries

private theorem distribute {p : Prop} [Decidable p] (a b : Option CommonOperand) :
    ok (if p then a else b) = (if p then ok a else ok b) := by
  split <;> rfl

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem classify (w : Str) (optional : Bool) :
    CommonOperand.parse w optional = ok (lookup w (catalogue optional)) := by
  simp only [CommonOperand.parse, core.str.traits.PartialEqStr.eq, bind_ok,
    decide_eq_true_eq, catalogue, lookup, distribute]

/-- Resolve a successful lookup using the complete numeric language.
An absent operand and an unrecognized head remain separate cases. -/
def width (tag : CommonOperand) (next : Option String) : Std.Usize :=
  match tag with
  | .Flag => 0#usize
  | .Required => 1#usize
  | .Threads => if next.any CliDriver.numeric then 1#usize else 0#usize
  | .G => if next.any CliDriver.smallData then 1#usize else 0#usize

def encode (next : Option String) (h : ∀ s ∈ next, s.toByteArray.size ≤ Std.U32.max) : Option Str :=
  next.pmap (fun s hs => toStr s hs) h

theorem count (tag : CommonOperand) (next : Option String)
    (h : ∀ s ∈ next, s.toByteArray.size ≤ Std.U32.max) :
    tag.count (encode next h) = ok (width tag next) := by
  cases next with
  | none => cases tag <;> simp only [encode, Option.pmap, CommonOperand.count, bind_ok] <;> rfl
  | some s =>
    obtain ⟨threads, small⟩ := CliNumeric.lookahead s (h s rfl)
    cases tag
    · rfl
    · rfl
    · simp only [encode, Option.pmap, CommonOperand.count, threads, bind_ok, width, Option.any]
      by_cases yes : CliDriver.numeric s <;> simp [yes, core.option.Option.is_some] <;> rfl
    · simp only [encode, Option.pmap, CommonOperand.count, small, bind_ok, width, Option.any]
      by_cases yes : CliDriver.smallData s <;> simp [yes, core.option.Option.is_some] <;> rfl

theorem owned (w : Str) (optional : Bool) (tag : CommonOperand) (next : Option String)
    (h : ∀ s ∈ next, s.toByteArray.size ≤ Std.U32.max)
    (hit : lookup w (catalogue optional) = some tag) :
    CommonOperand.parse w optional = ok (some tag) ∧
    tag.count (encode next h) = ok (width tag next) :=
  ⟨by rw [classify, hit], count tag next h⟩

end CliCommon.Extracted
