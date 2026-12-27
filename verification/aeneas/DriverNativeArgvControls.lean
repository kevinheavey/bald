import DriverNativeArgv
import DriverDriverEmulation
import DriverGnuDomainExamples

namespace LinkReference.Equivalence.DriverNativeArgv
open Aeneas Aeneas.Std Result DriverGnuDomain DriverDriverSelect
open bald_args_types bald_args_types.bald_args_spelling

/-- With no payload the native branch still consumes the header and
activates the parser. No word contract or memory addresses are needed. -/
theorem headerOnly (word : Word) :
    prepare word (collect [toStr "--bald-internal-native-argv"]) =
      ok (⟨true, [], 0⟩, []) := by
  simp [ordered, prepare, header, visit, emptyParse]

/-- With payload the write through the mutable iterator must occur, even
when the spelling of the returned word differs. -/
theorem writeBack (word : Word) (x : Str) :
    prepare word [toStr "--bald-internal-native-argv", x] =
      let r := word ⟨true, [], 0⟩ x
      ok (r.2, [r.1]) := by
  simp [prepare, header, visit, emptyParse]

open DriverDriverEmulation (unix_bfd literalBytes)

theorem inhabited (word : Word) :
    options word (fun _ => none) () ((argv false ["a.o"]).map encode) (some bfd.val) =
      ok ⟨some bfd.val, line callerOnly, false, none, true, ["LDEMULATION"],
          ⟨false, [], 0⟩, (), false, none, none, none⟩ :=
  direct unix_bfd callerOnly word _ rfl ()

theorem changedEnvironment (word : Word) (value : Str) (probe : Bool) (banner : Option String)
    (rejected : Nat) :
    inner word (fun _ => some value) () (some (probe, banner, rejected))
        ((argv false ["a.o"]).map encode) (some bfd.val) false =
      ok ⟨some bfd.val, line callerOnly, false, some value, true, ["LDEMULATION"],
          ⟨false, [], 0⟩, (), true, some probe, some banner, some rejected⟩ :=
  handoff unix_bfd callerOnly word _ _ _ _

private def ld := toStr "ld"

private theorem bare : UnixName ld := by
  refine ⟨by with_unfolding_all rfl, ?_⟩
  have len := Slice.length_ineq ld
  have same : Slice.from ld.val len = ld := by
    apply Slice.ext
    rw [Slice.from_val]
  rw [std.ffi.os_str.OsStr.to_str, dite_eq_left len, same, ld, literalBytes]
  simp [ByteArray.validateUTF8_eq_true_iff, String.isValidUTF8]

private theorem shortName : program.name (some ld.val) = ok (some ld) := by
  have len : Slice.len ld = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp [ld, LiteralText.toStr_val]
    rfl
  have short : Usize.checked_sub 2#usize 4#usize = none := by
    have s := Usize.checked_sub_bv_spec 2#usize 4#usize
    cases e : Usize.checked_sub 2#usize 4#usize with
    | none => rfl
    | some z => rw [e] at s; have := s.1; scalar_tac
  simp [program.name, core.option.Try.branch, std.path.Path.new,
    std.ffi.os_str.OsStr.Insts.CoreConvertAsRefOsStr.as_ref, bare.file, bare.text,
    core.str.Str.len, len, short, lift]

attribute [local implicit_reducible] Str

/-- Plain ld bypasses the environment even if a value is available. -/
theorem changedProgram (word : Word) (env : String → Option Str) :
    options word env () ((argv false ["a.o"]).map encode) (some ld.val) =
      ok ⟨some ld.val, line callerOnly, false, none, false, [],
          ⟨false, [], 0⟩, (), false, none, none, none⟩ := by
  have flag : core.option.Option.is_some_and P.Insts.CoreOpsFunctionFnOnceTupleShared0OsStrBool
      (some ld.val) names_ld_bfd = ok false := by
    simp [P.Insts.CoreOpsFunctionFnOnceTupleShared0OsStrBool.call_once, names_ld_bfd,
      shortName, names_ld_bfd.closure.Insts.CoreOpsFunctionFnOnceTupleShared1StrBool.call_once,
      core.str.Str.eq_ignore_ascii_case]
    rw [ite_eq_right (by simp [ld, LiteralText.toStr_val]; decide +kernel)]
    simp only [program.ends_with_ignore_case, core.str.Str.as_bytes, bind_ok]
    rw [ite_eq_right (by simp [ld, LiteralText.toStr_val]; decide +kernel)]
  rw [show (argv false ["a.o"]).map encode = (line callerOnly).val by rw [line, Slice.from_val]]
  simp only [options, inner, ordinary callerOnly, bind_ok, flag]
  simp

#print axioms headerOnly
#print axioms writeBack
#print axioms inhabited
#print axioms changedEnvironment
#print axioms changedProgram
end LinkReference.Equivalence.DriverNativeArgv
