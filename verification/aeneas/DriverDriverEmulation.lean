import ArgsTypes
import IteratorStream
import LiteralText

/-! GNU emulation for the bare Unix name ld.bfd. This extraction starts
at bald_args_pe_gnu::emulation via its consumer bald-args-types. It
includes the program name and target checks. ProgramDriver::for_program
is upstream. Nothing here assumes a result of the option scanner. -/
open Aeneas Aeneas.Std Result bald_args_types
namespace LinkReference.Equivalence.DriverDriverEmulation
open bald_driver_options bald_args_types.bald_args_pe_gnu bald_args_spelling
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

attribute [local implicit_reducible] Str

def bfd : std.ffi.os_str.OsStr := Slice.val (toStr "ld.bfd")

private theorem decoded : std.ffi.os_str.OsStr.to_str bfd = ok (some (toStr "ld.bfd")) := by
  have h : bfd.length ≤ Std.Usize.max := Slice.length_ineq (toStr "ld.bfd")
  have valid : (Str.utf8 (Slice.from bfd h)).validateUTF8 = true := by
    rw [ByteArray.validateUTF8_eq_true_iff]
    have eq : Str.utf8 (Slice.from bfd h) = "ld.bfd".toByteArray := by
      apply ByteArray.ext
      apply Array.toList_inj.mp
      with_unfolding_all rfl
    rw [eq]
    exact "ld.bfd".isValidUTF8
  rw [std.ffi.os_str.OsStr.to_str,dite_eq_left h,ite_eq_left valid,ok.injEq,Option.some.injEq]
  apply Slice.ext
  rw [Slice.from_val]
  rfl

private theorem basename : program.name (some bfd) = ok (some (toStr "ld.bfd")) := by
  have file : std.path.Path.file_name bfd = ok (some bfd) := by with_unfolding_all rfl
  have len : core.str.Str.len (toStr "ld.bfd") = ok 6#usize := by
    simp [core.str.Str.len]
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val]
    decide +kernel
  have sub : Std.Usize.checked_sub 6#usize 4#usize = some 2#usize := by
    have spec := Std.Usize.checked_sub_bv_spec 6#usize 4#usize
    split at spec
    · rename_i z eq
      rw [eq,Option.some.injEq]
      scalar_tac
    · scalar_tac
  simp only [program.name,core.option.Try.branch,bind_ok,std.path.Path.new,
    std.ffi.os_str.OsStr.Insts.CoreConvertAsRefOsStr.as_ref,file,decoded,len,lift,sub]
  have boundary : Str.boundary (toStr "ld.bfd") (2#usize).val = true := by decide +kernel
  have ne : core.str.Str.eq_ignore_ascii_case (Slice.drop (toStr "ld.bfd") 2#usize) (toStr ".exe") =
      ok false := by
    simp [core.str.Str.eq_ignore_ascii_case]
    decide +kernel
  simp only [boundary,ite_true,ne,ite_false,Bool.false_eq_true,core.str.Str.get,core.str.traits.SliceIndexRangeFromUsizeStr,Str.rangeIndex,
    core.str.Str.split_at,core.option.Option.is_some_and,bind_ok,
    program.name.closure.Insts.CoreOpsFunctionFnOnceTupleShared1StrBool.call_once]

theorem machine : scan.program_machine (some bfd) = ok none := by
  have target : program.target (some bfd) = ok none := by
    simp only [program.target,core.option.Try.branch,basename,bind_ok,std.path.Path.new,
      std.ffi.os_str.OsStr.Insts.CoreConvertAsRefOsStr.as_ref]
    simp only [show (Slice.val (toStr "-ld.lld")).isSuffixOf (Slice.val (toStr "ld.bfd")) = false by decide +kernel,
      show (Slice.val (toStr "-ld.bfd")).isSuffixOf (Slice.val (toStr "ld.bfd")) = false by decide +kernel,
      show (Slice.val (toStr "-ld.gold")).isSuffixOf (Slice.val (toStr "ld.bfd")) = false by decide +kernel,
      show (Slice.val (toStr "-ld")).isSuffixOf (Slice.val (toStr "ld.bfd")) = false by decide +kernel,
      core.str.Str.strip_suffix,List.find?_cons,List.find?_nil,
      Option.map_none,bind_ok,core.option.Option.or_else,
      program.target.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared1Str.call_once,
      program.target.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared1Str.call_once,
      program.target.closure_2.Insts.CoreOpsFunctionFnOnceTupleOptionShared1Str.call_once,
      program.target.closure_3.Insts.CoreOpsFunctionFnOnceTupleOptionShared1Str.call_once]
    have parent : std.path.Path.parent bfd = ok (some []) := by
      have parts : bfd.splitOn 47#u8 = [bfd] := by decide +kernel
      simp only [std.path.Path.parent,parts]
      with_unfolding_all rfl
    have empty : std.path.Path.file_name [] = ok none := by with_unfolding_all rfl
    simp [parent,empty,core.option.Try.branch,core.option.FromResidual.from_residual]
  simp [scan.program_machine,target,core.option.Try.branch,core.option.FromResidual.from_residual]

#print axioms machine
end LinkReference.Equivalence.DriverDriverEmulation
