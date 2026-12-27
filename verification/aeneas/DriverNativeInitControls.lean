import DriverNativeInit
import DriverSelectedCallMutation

namespace LinkReference.Equivalence.DriverNativeInit
open Aeneas Aeneas.Std Result
open DriverGnuDomain (argv)
open DriverNativeArgv (Word Cut encode line)
open DriverNativeSelector (pairDomain)
open DriverDriverEmulation (bfd)
open DriverDriverSelect (lld)
open bald_args_types.bald_args_pe_gnu (ParserDriver)

variable {σ D R : Type} [bald_args_types.Foreign σ]

section Lld
open bald_args_types bald_args_types.bald_args_spelling DriverDriverSelect
open DriverDriverEmulation (unix_lld)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

-- Specialize the suffix argument of DriverDriverSelectName to ld.lld.
private theorem six : Slice.len (bytes lld) = 6#usize := by
  apply UScalar.eq_of_val_eq
  simp [bytes, lld, LiteralText.toStr_val]
  rfl

private theorem suffix :
    core.str.Str.get core.str.traits.SliceIndexRangeFromUsizeStr lld ⟨2#usize⟩ =
      ok (some (toStr ".lld")) := by
  have boundary : Str.boundary lld 2 = true := by
    simp [Str.boundary, lld, LiteralText.toStr_val]
    right; rfl
  simp [core.str.Str.get, core.str.traits.SliceIndexRangeFromUsizeStr,
    Str.rangeIndex, boundary, core.str.Str.split_at]
  congr 1
  apply Slice.ext
  simp [Slice.drop, lld, LiteralText.toStr_val]
  rfl

private theorem subtract : Usize.checked_sub 6#usize 4#usize = some 2#usize := by
  obtain ⟨z,run,_,v⟩ := Straight.minusSize 6#usize 4#usize (by scalar_tac)
  have hz : z = 2#usize := UScalar.eq_of_val_eq v
  rw [hz] at run
  rw [Usize.checked_sub, core.num.checked_sub_UScalar, run]
  rfl

private theorem name_lld (os : UnixName lld) :
    program.name (some lld.val) = ok (some lld) := by
  simp [program.name, core.option.Try.branch, std.path.Path.new,
    std.ffi.os_str.OsStr.Insts.CoreConvertAsRefOsStr.as_ref, os.file, os.text,
    core.str.Str.len, show Slice.len lld = 6#usize from six, subtract, lift, suffix,
    program.name.closure.Insts.CoreOpsFunctionFnOnceTupleShared1StrBool.call_once,
    core.str.Str.eq_ignore_ascii_case, LiteralText.toStr_val]
  intro h
  exact absurd h (by decide +kernel)


attribute [local implicit_reducible] Str
private theorem flag : core.option.Option.is_some_and P.Insts.CoreOpsFunctionFnOnceTupleShared0OsStrBool
    (some lld.val) names_ld_bfd = ok false := by
  simp [P.Insts.CoreOpsFunctionFnOnceTupleShared0OsStrBool.call_once, names_ld_bfd,
    name_lld unix_lld, names_ld_bfd.closure.Insts.CoreOpsFunctionFnOnceTupleShared1StrBool.call_once,
    core.str.Str.eq_ignore_ascii_case]
  rw [ite_eq_right (by simp [lld, LiteralText.toStr_val]; decide +kernel)]
  simp only [program.ends_with_ignore_case, core.str.Str.as_bytes, bind_ok]
  rw [ite_eq_right (by simp [lld, LiteralText.toStr_val]; decide +kernel)]

/-- ld.lld actually reaches the selector, with no environment read and
the same prepared words. The selector cannot return the GNU parser. -/
theorem wrongProgram (strip : Bool) (word : Word) (diag : D)
    (banner : Option String) (rejected : R) :
    let entry := DriverNativeArgv.link word (fun _ => none) diag
      ((argv strip ["a.o","b.o"]).map encode) lld.val false banner rejected
    ∃ c : Cut D R, entry = ok c ∧
      c = ⟨some lld.val, line (pairDomain strip), false, none, false, [],
        ⟨false, [], 0⟩, diag, true, some false, some banner, some rejected⟩ ∧
      ParserDriver.select c.program c.argv c.defaultPe c.emulation ≠ ok .Gnu := by
  let h := pairDomain strip
  refine ⟨_,?_,rfl,DriverSelectedCall.changedProgram (line h)⟩
  rw [show (argv strip ["a.o","b.o"]).map encode = (line h).val by rw [line, Slice.from_val]]
  simp only [DriverNativeArgv.link, DriverNativeArgv.inner, DriverNativeArgv.ordinary h,
    bind_ok, flag]
  simp

end Lld

/-- The same yields and link slots with a real override select PE.
The GNU flag changes and the preamble still performs exactly one read. -/
theorem overridePE (strip : Bool) (word : Word) (diag : D)
    (banner : Option String) (rejected : R) :
    DriverNativeSelector.select (DriverNativeArgv.link word
      (fun key => if key = "LDEMULATION" then some (toStr "i386pe") else none)
      diag ((argv strip ["a.o","b.o"]).map encode) bfd false banner rejected) =
      ok (⟨some bfd, line (pairDomain strip), false, some (toStr "i386pe"), true,
        ["LDEMULATION"], ⟨false, [], 0⟩, diag, true, some false, some banner, some rejected⟩,
        .GnuPe .I386, false, false) :=
  DriverNativeSelector.peOverride (pairDomain strip) word _ rfl diag banner rejected

local instance : bald_args_types.Foreign Unit where
  function0 _ := fail .panic
  function1 _ _ := fail .panic
  function2 _ := fail .panic
  function3 _ _ := fail .panic
  function4 _ _ := fail .panic

/-- A concrete callback would replace every word if it were reached. -/
theorem witness (strip : Bool) :
    let args := argv strip ["a.o","b.o"]
    let entry := DriverNativeArgv.link (fun p _ => (toStr "-m",p)) (fun _ => none)
      7 (args.map encode) bfd false (some "banner") 12
    ∃ (c : Cut Nat Nat) (r : DriverCommandInit.Reached Nat Nat),
      entry = ok c ∧ DriverNativeSelector.select entry = ok (c,.Gnu,false,true) ∧
      c.reads = ["LDEMULATION"] ∧ c.banner = some (some "banner") ∧
      DriverCommandInit.parse_with_diagnostics_inner
        (DriverCommandInit.gnu c.diagnostics DriverSelectedCall.plain c.rejected none .inputs args) =
        some r ∧ r.call.errors = (7,[]) ∧ r.call.rejected = some 12 ∧
      c.argv.val = r.call.input.1.map CommandWords.str := by
  obtain ⟨c,p,r,start,rfl,picked,_,rfl,_,_,hit,errors,_,_,_,_,_,_,_,slot,_,_,words,_,
    _,_,driver,lld,_⟩ := linkInputs strip (fun p _ => (toStr "-m",p)) (7 : Nat)
      (some "banner") (12 : Nat)
  rw [lld,driver] at picked
  exact ⟨_,r,start,picked,rfl,rfl,hit,errors,slot,words⟩

#print axioms wrongProgram
#print axioms overridePE
#print axioms witness
end LinkReference.Equivalence.DriverNativeInit
