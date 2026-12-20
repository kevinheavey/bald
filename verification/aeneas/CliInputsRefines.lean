import CliInputs
import CliArgs

/-! The four flags in a saved input scope. Everything else comes from
the current state, including the complete prefix of previous inputs. -/
open Aeneas Aeneas.Std Result alloc.vec bald_args_state
open bald_args_state.bald_args_brackets bald_args_state.bald_args_common
namespace CliArgs.Extracted

variable {σ : Type} [Payloads σ]

def flags (s : InputState) : Settings :=
  ⟨s.link_static, s.whole_archive, s.as_needed, s.copy_needed⟩

def saved (f : Settings) : SavedInputState := ⟨f.needed, f.copy, f.whole, f.archive⟩

def restore (s : InputState) (f : Settings) : InputState :=
  { s with
    link_static := f.archive, whole_archive := f.whole,
    as_needed := f.needed, copy_needed := f.copy }

theorem underflow (s : InputState) (stack : Vec SavedInputState) (h : stack.val = []) :
    s.pop_state stack = ok (false, s, stack) := by
  simp [InputState.pop_state, Vec.pop_empty stack h]

theorem pop (s : InputState) (f : Settings) (before after : Vec SavedInputState)
    (h : after.val = before.val ++ [saved f]) :
    s.pop_state after = ok (true, restore s f, before) := by
  simp [InputState.pop_state, Vec.pop_last before _ after h, saved, restore]

theorem scope (start current : InputState) (stack : Vec SavedInputState)
    (room : stack.val.length < Std.Usize.max) :
    ∃ pushed, start.push_state stack = ok pushed ∧
      pushed.val = stack.val ++ [saved (flags start)] ∧
      current.pop_state pushed = ok (true, restore current (flags start), stack) := by
  have success := Vec.push_spec stack (saved (flags start)) room
  have returned {m : Result (Vec SavedInputState)} {P} (h : WP.spec m P) :
      ∃ v, m = ok v ∧ P v := by cases m <;> simp_all
  obtain ⟨v, push, contents⟩ := returned success
  exact ⟨v, push, contents, pop _ _ _ _ contents⟩

def lazyFlag (g : InputGroups) : Bool :=
  g.coff_lazy.getD (match g.lld.position with
    | .LibraryGroup | .UngroupedLibrary => true
    | _ => false)

def number (g : InputGroups) : Std.U32 :=
  let active := match g.grouping with
    | .Gnu depth => lazyFlag g || depth != 0#u32
    | .Lld => match g.lld.position with
      | .Group | .LibraryGroup => true
      | _ => false
  if active then g.ordinal else 0#u32

private theorem lazy_eq (g : InputGroups) : g.lazy = ok (lazyFlag g) := by
  rcases g with ⟨kind, ordinal, ⟨p, err, opened, libError⟩, coff⟩
  cases p <;> cases coff <;>
    simp [InputGroups.lazy, Position.lazy, lazyFlag, core.option.Option.unwrap_or]

private theorem number_eq (g : InputGroups) : g.operand_group = ok (number g) := by
  rcases g with ⟨kind, ordinal, ⟨p, err, opened, libError⟩, coff⟩
  cases kind with
  | Gnu depth =>
    cases h : lazyFlag ⟨.Gnu depth, ordinal, ⟨p, err, opened, libError⟩, coff⟩ <;>
      simp [number, InputGroups.operand_group, InputGroups.grouped, InputGroups.group,
        lazy_eq, h, scan.Ordinal.get]
    split <;> simp_all
  | Lld =>
    cases p <;>
      simp [number, InputGroups.operand_group, InputGroups.grouped, InputGroups.group,
        Position.grouped, scan.Ordinal.get]

def capture (s : InputState) (direct : Bool) (k : InputKind) : Input :=
  { kind := k, direct, script_applied := false, weak := false
    as_needed := (flags s).needed, copy_needed := (flags s).copy
    whole_archive := (flags s).whole, link_static := (flags s).archive
    binary := s.binary_format, lazy := lazyFlag s.groups, group := number s.groups }

theorem input (s : InputState) (direct : Bool) (k : InputKind) :
    InputState.input direct s k = ok (capture s direct k) := by
  simp [InputState.input, lazy_eq, number_eq, capture, flags]

end CliArgs.Extracted
