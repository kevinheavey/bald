import AutoGnu
import ParseRun
import Evaluate

/-! **An example for the rule of GNU `ld`**: Bald runs on files and names like those of MinGW, and the claim's rule says the same. -/
open Aeneas Aeneas.Std Result bald_pe_auto_export
open PeParts (spelled)
open PeLink (gnuReserved)
open AutoFilter (bytes)
namespace AutoExample

def text (s : String) (h : (bytes s).length ≤ 255 := by decide) : Slice Std.U8 := .from (bytes s) (by scalar_tac)

/-- A startup file in a library, a library of the runtime, and a program's function and entry point on i386. -/
run_def one : gnu_allows (text "lib/libx.a(crt2.o)") (text "greet") false
run_def two : gnu_allows (text "/mingw/lib/libgcc.dll.a(d.o)") (text "greet") false
run_def three : gnu_allows (text "dir/main.o") (text "_greet") true
run_def four : gnu_allows (text "dir/main.o") (text "_DllMain@12") true

theorem shared : (one,two,three,four) = (false,false,true,false) := by decide +kernel

/-- By the claim's rule `greet` is exported from `main.o`, but not from a startup file. -/
theorem agreed : (!(gnuReserved .i386).has (if (spelled (text "_greet").val).startsWith "_" then ((spelled (text "_greet").val).drop 1).toString else spelled (text "_greet").val) &&
      !(gnuReserved .i386).hides #[] #[] (spelled (text "dir/main.o").val)) = three :=
  ParseRun.same ((AutoGnu.gnu_ok (text "dir/main.o") (text "_greet") true (by decide +kernel)).symm.trans three_run)
theorem hidden : (!(gnuReserved .x64).has (spelled (text "greet").val) && !(gnuReserved .x64).hides #[] #[] (spelled (text "lib/libx.a(crt2.o)").val)) = one :=
  ParseRun.same ((AutoGnu.gnu_ok (text "lib/libx.a(crt2.o)") (text "greet") false (by decide +kernel)).symm.trans one_run)

#print axioms shared
#print axioms agreed
#print axioms hidden
end AutoExample
