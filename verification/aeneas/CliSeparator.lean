import CliTail.Funs
import CliInputsRefines
import IteratorStream

/-! The separator owns a whole suffix, including switch-looking words.
Use the executable input constructor and vector append. Native transport
is a parameter. The two group settings use the existing Rust extraction. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator IteratorStream
open Aeneas.Std.alloc.vec

namespace CliTail

variable {σ : Type} [Platform σ]
abbrev State := bald_args_state.InputState
abbrev File := bald_args_common.Input

/-- Every entry is a direct file, at the same group position and with
the same command-line settings as at the separator. -/
def file (s : State) (w : Str) (path : Option Platform.Path) : File :=
  { kind := match path with
    | none => .File (.Borrowed w)
    | some p => .NativeFile p
    direct := true
    script_applied := false
    as_needed := s.as_needed
    copy_needed := s.copy_needed
    whole_archive := s.whole_archive
    weak := false
    lazy := CliArgs.Extracted.lazyFlag s.groups
    binary := s.binary_format
    link_static := s.link_static
    group := CliArgs.Extracted.number s.groups }

def state (s : State) (p : Platform.Decoder) (v : Vec File) : State :=
  { s with native_argv := p, inputs := v }

theorem literal (s : State) (p : Platform.Decoder) (v : Vec File) (w : Str)
    (path : Option Platform.Path) (fit : v.val.length < Std.Usize.max) :
    ∃ u : Vec File, u.val = v.val ++ [file s w path] ∧
      joined.literal (state s p v) w path = ok (state s p u) := by
  have returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
      ∃ u, m = ok u ∧ P u := by cases m <;> simp_all
  obtain ⟨u, push, hu⟩ := returned (Vec.push_spec v (file s w path) fit)
  refine ⟨u, hu, ?_⟩
  cases path <;> simp only [joined.literal, core.convert.IntoFrom.into,
    alloc.borrow.CowAStrString.Insts.CoreConvertFromSharedAStr.from,
    bald_args_state.InputState.input, bald_args_brackets.InputGroups.lazy,
    bald_args_brackets.InputGroups.operand_group, CliArgs.Extracted.lazy_eq,
    CliArgs.Extracted.number_eq, bind_ok]
  all_goals
    simp only [file] at push
    simp [state, push]

variable {I : Type} (it : Iterator I Str)

def drain (s : State) (keep : Bool) (i : I) (p : Platform.Decoder) (v : Vec File) :=
  joined.separator_loop it i p v s.lib_dirs s.as_needed s.copy_needed s.whole_archive
    s.link_static s.binary_format s.groups s.lld_options s.default_dirlist keep

def stop (s : State) (r : core.result.Result Bool String) (j : I) (p : Platform.Decoder)
    (v : Vec File) :=
  ok (r, j, p, v, s.lib_dirs, s.as_needed, s.copy_needed, s.whole_archive,
      s.link_static, s.binary_format, s.groups, s.lld_options, s.default_dirlist)

variable (s : State) (keep : Bool) (i j : I) (p q : Platform.Decoder)
    (v u : Vec File) (w : Str)

theorem finished (endOfStream : it.next i = ok (none, j)) :
    drain it s keep i p v = stop s (.Ok true) j p v := by
  unfold drain joined.separator_loop
  rw [loop.eq_1]
  simp [joined.separator_loop.body, endOfStream, stop]

theorem invalid (e : String) (read : it.next i = ok (some w, j))
    (err : Platform.decode p w = (.Err e, q)) :
    drain it s keep i p v = stop s (.Err e) j q v := by
  unfold drain joined.separator_loop
  rw [loop.eq_1]
  simp [joined.separator_loop.body, read, bald_native_argv.Parse.operand, err,
    core.result.Result.Insts.CoreOpsTry.branch, stop,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

theorem discard (path : Option Platform.Path) (read : it.next i = ok (some w, j))
    (decoded : Platform.decode p w = (.Ok path, q)) :
    drain it s false i p v = drain it s false j q v := by
  unfold drain joined.separator_loop
  rw [loop.eq_1]
  simp [joined.separator_loop.body, read, bald_native_argv.Parse.operand, decoded,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem append (path : Option Platform.Path) (read : it.next i = ok (some w, j))
    (decoded : Platform.decode p w = (.Ok path, q))
    (added : joined.literal (state s q v) w path = ok (state s q u)) :
    drain it s true i p v = drain it s true j q u := by
  unfold drain joined.separator_loop
  rw [loop.eq_1]
  simp only [state] at added
  simp [joined.separator_loop.body, read, bald_native_argv.Parse.operand, decoded,
    core.result.Result.Insts.CoreOpsTry.branch, added]

theorem untouched (other : w ≠ toStr "--") :
    joined.separator it w i s keep = ok (.Ok false, s, i) := by
  simp [joined.separator, core.cmp.impls.PartialEqShared.ne,
    core.str.traits.PartialEqStr.eq, other]

end CliTail
