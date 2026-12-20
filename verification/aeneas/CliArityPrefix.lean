import CliArityOrder
import CliNamesRefines

/-! Prefix rules that precede table lookup. None falls through.
Returning some zero commits to a flag with no separate operand. -/
open Aeneas Aeneas.Std Result CliText CliNumeric CliChoice.Extracted
namespace CliWidths

attribute [local implicit_reducible] Str
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

def bfd : Driver → Bool
  | .Gnu => true
  | _ => false

def first (d : Driver) (w : Str) : Option Std.Usize :=
  match d with
  | .Coff => none
  | _ =>
    if w = toStr "-L" ∨ w = toStr "-o" then some 1#usize
    else if bfd d && w == toStr "--export" then some 0#usize
    else if w = toStr "-m" then
      match d with
      | .Macho => some 0#usize
      | _ => some 1#usize
    else if (bytes (toStr "-L")).isPrefixOf (bytes w) then some 0#usize
    else if bfd d && (names.joined w).isSome then some 0#usize
    else if unix d && (bytes (toStr "-l")).isPrefixOf (bytes w) then
      some (if w = toStr "-l" then 1#usize else 0#usize)
    else none

theorem amount (b : Bool) :
    core.convert.num.FromUsizeBool.from b = if b then 1#usize else 0#usize := by
  cases b <;> rfl

theorem early (d : Driver) (w : Str) (edges : AsciiEdges w) :
    scan.prefix_count d w = ok (first d w) := by
  cases d <;> simp [scan.prefix_count, first, bfd, unix, Driver.Insts.CoreCmpPartialEqDriver.eq,
    Discriminant.read_discriminant, Driver.read_discriminant, core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, starts, bald_args_spelling.scan.joined_emulation,
    joined w edges, core.option.Option.is_some, amount, Aeneas.Std.lift]
  all_goals split_ifs <;> simp_all [identical]

open core.str.pattern in
theorem hasEquals (w : Str) :
    core.str.Str.contains PatternChar w '=' = ok (decide (61#u8 ∈ bytes w)) := by
  have delimiter : character '=' = [61#u8] := by decide +kernel
  obtain ⟨v, found, spec⟩ := CliText.split w '=' 61#u8 delimiter
  have map := congrArg (fun p => Option.isSome p) spec
  simp only [core.str.Str.split_once, Result.ok.injEq] at found
  subst v
  simp only [Option.isSome_map] at map
  unfold core.str.Str.contains
  rw [map]
  unfold partition
  split <;> simp_all

end CliWidths
