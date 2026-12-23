import ArgsPeDefaults
import PeOutputName
import Straight

/-! The image that lld-link names after the first input, and the import library beside a DLL. -/
open Aeneas Aeneas.Std Result bald_args_pe_defaults
namespace PeDefaults
set_option linter.unusedSimpArgs false

/-- The extension of the image. A driver that is also a DLL is named as a DLL. -/
def extension (shared driver : Bool) : List Std.U8 :=
  Slice.val (if shared then toStr "dll" else if driver then toStr "sys" else toStr "exe")

private theorem named (path : List Std.U8) (e : Str) (fits : path.length + 1 + (Slice.val e).length ≤ Usize.max) :
    bald_args_pe.coff_output_with_extension path e = ok (PeOutputName.stem path ++ 46#u8 :: Slice.val e) := by
  have small : path.length ≤ Usize.max := by omega
  obtain ⟨file,run,is⟩ := PeOutputName.name_exact (Slice.from path small) e (by simpa using fits)
  have run : bald_args_pe_defaults.bald_args_pe.coff_name (Slice.from path small) e = ok file := run
  have start : std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.as_bytes path = ok (Slice.from path small) := by
    unfold std.ffi.os_str.OsStr.Insts.StdOsUnixFfiOs_strOsStrExt.as_bytes; rw [dite_eq_left small]
  unfold bald_args_pe.coff_output_with_extension
  refine (Straight.pass rfl _).trans ((Straight.pass start _).trans ((Straight.pass rfl _).trans ((Straight.pass run _).trans ?_)))
  refine (Straight.pass rfl _).trans ?_
  refine Eq.trans (b := ok file.val) rfl ?_
  rw [is,Slice.from_val]

private theorem three (e : Str) (h : e ∈ [toStr "dll",toStr "sys",toStr "exe",toStr "lib"]) : (Slice.val e).length = 3 := by
  revert e; decide +kernel

/-- The image is named after the file name of the first input, for names of any bytes. -/
theorem image_exact (first : List Std.U8) (shared driver : Bool) (fits : first.length + 4 ≤ Usize.max) :
    image_name first shared driver = ok (PeOutputName.stem first ++ 46#u8 :: extension shared driver) := by
  cases shared <;> cases driver <;>
    simp only [image_name,std.path.Path.new,std.ffi.os_str.OsStr.Insts.CoreConvertAsRefOsStr,extension,ite_true,Bool.false_eq_true,ite_false,
      std.ffi.os_str.OsStr.Insts.CoreConvertAsRefOsStr.as_ref,bind_ok,bind_tc_ok] <;>
    exact named _ _ (by rw [three _ (by simp)]; omega)

/-- A DLL gets an import library named after the image, unless a library was named, `/noimplib` was given or the
MinGW driver runs the link. -/
theorem library_exact (pe : bald_args_pe.PeArgs) (shared : Bool) (image : List Std.U8) (fits : image.length + 4 ≤ Usize.max) :
    default_import_library pe shared image = ok {pe with
      out_implib := if shared && !pe.lld_mingw && !pe.no_implib then
        some (pe.out_implib.getD (PeOutputName.stem image ++ 46#u8 :: Slice.val (toStr "lib"))) else pe.out_implib} := by
  have library := named image (toStr "lib") (by rw [three _ (by simp)]; omega)
  unfold default_import_library
  cases shared <;> cases a : pe.lld_mingw <;> cases b : pe.no_implib <;> cases c : pe.out_implib <;>
    simp [library,core.option.Option.is_none,c] <;> cases pe <;> simp_all

#print axioms image_exact
#print axioms library_exact
end PeDefaults
