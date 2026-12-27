import ArgsTypes
import LoopRounds
import Straight
import LiteralText

/-! Unix launch names in the production driver selector. The path and
UTF-8 conversion calls are external. Neither the spelling nor the
driver classification is supplied by their contract. -/
namespace DriverDriverSelect
open Aeneas Aeneas.Std Result bald_args_types
open bald_args_spelling bald_args_spelling.program
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {σ : Type} [Foreign σ] [Calls σ]

def bfd := toStr "ld.bfd"

/-- A bare ASCII filename is its own Unix final component, and decoding
its UTF-8 bytes succeeds. No requirements on other inputs. -/
structure UnixName (s : Str) : Prop where
  file : std.path.Path.file_name s.val = ok (some s.val)
  text : std.ffi.os_str.OsStr.to_str s.val = ok (some s)

def bytes (s : Str) : Slice Std.U8 := s

theorem encoded (s : Str) :
    std.ffi.os_str.OsStr.as_encoded_bytes s.val = ok (bytes s) := by
  rw [std.ffi.os_str.OsStr.as_encoded_bytes, dite_eq_left (Slice.length_ineq s)]
  congr 1
  apply Slice.ext
  simp [bytes]

private theorem six : Slice.len (bytes bfd) = 6#usize := by
  apply UScalar.eq_of_val_eq
  simp [bytes, bfd, LiteralText.toStr_val]
  rfl

private theorem suffix :
    core.str.Str.get core.str.traits.SliceIndexRangeFromUsizeStr bfd ⟨2#usize⟩ =
      ok (some (toStr ".bfd")) := by
  have boundary : Str.boundary bfd 2 = true := by
    simp [Str.boundary, bfd, LiteralText.toStr_val]
    right; rfl
  simp [core.str.Str.get, core.str.traits.SliceIndexRangeFromUsizeStr,
    Str.rangeIndex, boundary, core.str.Str.split_at]
  congr 1
  apply Slice.ext
  simp [Slice.drop, bfd, LiteralText.toStr_val]
  rfl

private theorem subtract : Usize.checked_sub 6#usize 4#usize = some 2#usize := by
  obtain ⟨z,run,_,v⟩ := Straight.minusSize 6#usize 4#usize (by scalar_tac)
  have hz : z = 2#usize := UScalar.eq_of_val_eq v
  rw [hz] at run
  rw [Usize.checked_sub, core.num.checked_sub_UScalar, run]
  rfl

theorem name_bfd (os : UnixName bfd) :
    program.name (some bfd.val) = ok (some bfd) := by
  simp [program.name, core.option.Try.branch, std.path.Path.new,
    std.ffi.os_str.OsStr.Insts.CoreConvertAsRefOsStr.as_ref, os.file, os.text,
    core.str.Str.len, show Slice.len bfd = 6#usize from six, subtract, lift, suffix, program.name.closure.Insts.CoreOpsFunctionFnOnceTupleShared1StrBool.call_once,
    core.str.Str.eq_ignore_ascii_case, LiteralText.toStr_val]
  intro h
  exact absurd h (by decide +kernel)

private theorem components :
    flavor_loop2 (some bfd, core.str.pattern.PatternChar.literals '-') bfd = ok none := by
  have dash : core.str.pattern.locate (core.str.pattern.PatternChar.literals '-') bfd.val = none := by
    simp [core.str.pattern.character, bfd, LiteralText.toStr_val]
    rfl
  have start : core.str.iter.Split.Insts.CoreIterTraitsIteratorIteratorSharedAStr.next
      core.str.pattern.PatternChar (some bfd, core.str.pattern.PatternChar.literals '-') =
      ok (some bfd, none, core.str.pattern.PatternChar.literals '-') := by
    simp only [core.str.iter.Split.Insts.CoreIterTraitsIteratorIteratorSharedAStr.next, dash]
  unfold flavor_loop2
  rw [LoopRounds.more (y := (none, core.str.pattern.PatternChar.literals '-')) (by
    simp only [flavor_loop2.body, start]
    simp +decide [bfd, core.str.Str.eq_ignore_ascii_case, LiteralText.toStr_val])]
  apply LoopRounds.last
  simp [flavor_loop2.body, core.str.iter.Split.Insts.CoreIterTraitsIteratorIteratorSharedAStr.next]

def elfBytes := Array.to_slice (Array.make 6#usize
  [108#u8,100#u8,46#u8,108#u8,108#u8,100#u8])

private theorem mismatch : core.intrinsics.slice_prefix_mismatch (bytes bfd) elfBytes 6#usize = ok 1#i32 := by
  simp [core.intrinsics.slice_prefix_mismatch, bytes, elfBytes, bfd, LiteralText.toStr_val]
  rfl

theorem flavor_bfd (os : UnixName bfd) :
    flavor (some bfd.val) = ok none := by
  have len8 : (6#usize : Std.Usize) ≠ 8#usize := by scalar_tac
  have len4 : (6#usize : Std.Usize) ≠ 4#usize := by scalar_tac
  simp [flavor, core.option.Try.branch, std.path.Path.new,
    std.ffi.os_str.OsStr.Insts.CoreConvertAsRefOsStr.as_ref, os.file, encoded,
    lift, name_bfd os, core.str.Str.split]
  have h := mismatch
  unfold elfBytes at h
  simp +instances [six, len8, len4, h]
  exact components

def lld := toStr "ld.lld"

theorem flavor_lld (os : UnixName lld) :
    flavor (some lld.val) = ok (some .Elf) := by
  have len : Slice.len (bytes lld) = 6#usize := by
    apply UScalar.eq_of_val_eq
    simp [bytes, lld, LiteralText.toStr_val]
    rfl
  have same : core.intrinsics.slice_prefix_mismatch (bytes lld) elfBytes 6#usize = ok 0#i32 := by
    simp [core.intrinsics.slice_prefix_mismatch, bytes, elfBytes, lld, LiteralText.toStr_val]
    rfl
  unfold elfBytes at same
  simp [flavor, core.option.Try.branch, std.path.Path.new,
    std.ffi.os_str.OsStr.Insts.CoreConvertAsRefOsStr.as_ref, os.file, encoded,
    lift, len, same, show (6#usize : Std.Usize) ≠ 8#usize by scalar_tac,
    show (6#usize : Std.Usize) ≠ 4#usize by scalar_tac]
  rfl

#print axioms name_bfd
#print axioms flavor_bfd
#print axioms flavor_lld
end DriverDriverSelect
