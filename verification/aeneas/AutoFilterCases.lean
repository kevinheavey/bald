import PeAutoExport

/-! Small observations of what Bald exports as GNU `ld` if nobody names an export. -/
open Aeneas Aeneas.Std Result bald_pe_auto_export
namespace AutoFilterCases

private def word (s : String) : Slice Std.U8 :=
  .from ((s.toList.map fun c => ⟨BitVec.ofNat _ c.toNat⟩).take 60) (by simp only [List.length_take]; scalar_tac)

/-- For each file and name, on i386 or not. -/
def allowed (rows : List (String × String × Bool)) : Option (List Bool) := rows.mapM fun r => match (gnu_allows (word r.1) (word r.2.1) r.2.2).match with
  | .ok b => some b
  | _ => none

/-- A startup file counts in a directory and in a library, and only by its whole name. -/
def AutoStartup := allowed [("dir/crt2.o","f",false),("libx.a(crt2.o)","f",false),("xcrt2.o","f",false),("a.o","f",false)]
/-- The runtime's libraries end at the first dot. -/
def AutoRuntime := allowed [("/lib/libgcc.dll.a(x.o)","f",false),("libgcc(x.o)","f",false),("libgcc.a","f",false),("libm.a(x.o)","f",false)]
/-- Entry points have other names on i386. -/
def AutoEntry := allowed [("a.o","DllMain@12",false),("a.o","_DllMain@12",true),("a.o","DllMain",false),("a.o","_DllMain",true)]
/-- What a name begins or ends with. -/
def AutoAffix := allowed [("a.o","__rtti_x",false),("a.o","x_iname",false),("a.o","x__rtti_",false),("a.o","_inamex",false)]
end AutoFilterCases
