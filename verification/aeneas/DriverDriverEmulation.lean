import DriverDriverSelectName
import IteratorStream
import LiteralText

/-! GNU emulation for the bare Unix name ld.bfd. This extraction starts
at bald_args_pe_gnu::emulation via its consumer bald-args-types. It
includes the program name and target checks. The same extraction includes
ProgramDriver::for_program. Nothing here assumes a result of the option scanner. -/
open Aeneas Aeneas.Std Result bald_args_types
namespace LinkReference.Equivalence.DriverDriverEmulation
open bald_driver_options bald_args_types.bald_args_pe_gnu bald_args_spelling
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

attribute [local implicit_reducible] Str

def bfd : std.ffi.os_str.OsStr := DriverDriverSelect.bfd.val

theorem literalBytes (p : String) (h) : Str.utf8 (toStr p h) = p.toByteArray := by
  have eq : ByteArray.mk ((Slice.val (toStr p h)).map fun b => b.val.toUInt8).toArray =
      p.toByteArray := by
    apply ByteArray.ext
    rw [LiteralText.toStr_val,List.map_map]
    have id' : (fun x : UInt8 => (⟨x.toBitVec⟩ : Std.U8).val.toUInt8) = id := by
      funext x
      change x.toNat.toUInt8 = x
      simp
    simp [Function.comp_def,id']
  exact eq

private theorem decoded (p : String) (h) :
    std.ffi.os_str.OsStr.to_str (Slice.val (toStr p h)) = ok (some (toStr p h)) := by
  have len := Slice.length_ineq (toStr p h)
  have same : Slice.from (Slice.val (toStr p h)) len = toStr p h := by
    apply Slice.ext
    rw [Slice.from_val]
  rw [std.ffi.os_str.OsStr.to_str,dite_eq_left len,same,literalBytes]
  simp [ByteArray.validateUTF8_eq_true_iff,p.isValidUTF8]

theorem unix_bfd : DriverDriverSelect.UnixName DriverDriverSelect.bfd :=
  ⟨by with_unfolding_all rfl, decoded "ld.bfd" _⟩

theorem unix_lld : DriverDriverSelect.UnixName DriverDriverSelect.lld :=
  ⟨by with_unfolding_all rfl, decoded "ld.lld" _⟩

private theorem basename : program.name (some bfd) = ok (some (toStr "ld.bfd")) :=
  DriverDriverSelect.name_bfd unix_bfd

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

#print axioms unix_bfd
#print axioms unix_lld
#print axioms machine
end LinkReference.Equivalence.DriverDriverEmulation
