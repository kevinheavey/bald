import CliArityPrefix
import CliCommonRefines

/-! The production operand-count function, from the first byte of the
option to the number of separate argv entries to skip. Lookahead only
affects the numeric options and PE abbreviation handling. The iterator
will truncate the requested count at the end of the argument slice. -/
open Aeneas Aeneas.Std Result CliText CliNumeric
open bald_args_spelling.scan CliCommon.Extracted
namespace CliWidths

attribute [local implicit_reducible] Str
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

def number (w : Str) := CliDriver.numericBytes ((bytes w).map UScalar.val)
def leading (w : Str) := ((bytes w).map UScalar.val).head?.any CliDriver.decimal

def shared (tag : CommonOperand) (next : Option Str) : Std.Usize :=
  match tag with
  | .Flag => 0#usize
  | .Required => 1#usize
  | .Threads => if next.any number then 1#usize else 0#usize
  | .G => if next.any leading then 1#usize else 0#usize

theorem look (tag : CommonOperand) (next : Option Str) (edges : ∀ s ∈ next, AsciiEdges s) :
    tag.count next = ok (shared tag next) := by
  cases next with
  | none => cases tag <;> simp [CommonOperand.count, shared, amount]
  | some w =>
    cases tag <;> simp [CommonOperand.count, threads w (edges w rfl), small, shared, Option.any,
      number, leading, bytes, amount, core.option.Option.is_some]
    all_goals repeat' split <;> simp_all

def optional : Driver → Bool
  | .Native | .Ld | .Gnu | .GnuPe => true
  | _ => false

variable {σ : Type} [Tables σ]

def afterCommon (d : Driver) (w : Str) (next : Option Str) : Std.Usize :=
  let rest := fallback d w next
  match d with
  | .Macho | .Native => if w = toStr "-source_version" then 1#usize else rest
  | .Elf => if w = toStr "--section-ordering-file" then 1#usize else rest
  | _ => rest

def arity (d : Driver) (w : Str) (next : Option Str) : Std.Usize :=
  if (bytes w).head? = some 45#u8 ∧ 61#u8 ∉ bytes w then
    match first d w with
    | some n => n
    | none =>
      match lookup w (catalogue (optional d)) with
      | some tag => shared tag next
      | none => afterCommon d w next
  else 0#usize

private theorem dash (w : Str) :
    core.str.Str.starts_with core.str.pattern.PatternChar w '-' =
      ok (decide ((bytes w).head? = some 45#u8)) := by
  rw [startsChar, show core.str.pattern.character '-' = [45#u8] by decide +kernel]
  cases bytes w with
  | nil => rfl
  | cons x xs =>
    by_cases eq : x = 45#u8
    · subst x; simp
    · simp [eq, Ne.symm eq, List.isPrefixOf]

private theorem numerics (d : Driver) :
    d.llvm = ok (!optional d) := by cases d <;> rfl

theorem dispatch (d : Driver) (w : Str) (next : Option Str)
    (head : AsciiEdges w) (tail : ∀ v ∈ next, AsciiEdges v) :
    scan.operand_count d w next = ok (arity d w next) := by
  simp only [scan.operand_count, dash, bind_ok, decide_eq_true_eq, hasEquals, early d w head,
    numerics, show ∀ b : Bool, decide (¬ (!b) = true) = b by intro b; cases b <;> rfl, classify, arity]
  by_cases op : (bytes w).head? = some 45#u8
  · by_cases eq : 61#u8 ∈ bytes w
    · simp [op, eq]
    simp only [op, eq, not_false_eq_true, and_self, ↓reduceIte]
    cases first d w with
    | some => rfl
    | none =>
      simp only
      cases lookup w (catalogue (optional d)) with
      | some tag => exact look tag next tail
      | none =>
        cases d <;> simp [order, afterCommon]
        all_goals split_ifs <;> simp_all [identical]
  · simp [op]

/-- The two extractions use distinct Rust crate namespaces. -/
def convert : bald_driver_options.Driver → Driver
  | .Native => .Native
  | .Ld => .Ld
  | .Gnu => .Gnu
  | .GnuPe => .GnuPe
  | .Elf => .Elf
  | .Macho => .Macho
  | .Coff => .Coff
  | .Mingw => .Mingw

def table (d : bald_driver_options.Driver) := arity (convert d)

@[instance_reducible]
def implementation : bald_driver_options.scan.Arity Unit where
  count d := scan.operand_count (convert d)

theorem realizes (d : bald_driver_options.Driver) (w : Str) (next : Option Str)
    (head : AsciiEdges w) (tail : ∀ v ∈ next, AsciiEdges v) :
    let _ : bald_driver_options.scan.Arity Unit := implementation
    bald_driver_options.scan.operand_count d w next = ok (table d w next) :=
  dispatch (convert d) w next head tail

end CliWidths
