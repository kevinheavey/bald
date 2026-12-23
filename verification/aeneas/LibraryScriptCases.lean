import LibraryScript

/-! Read a few small library scripts. -/
open Aeneas Aeneas.Std Result
open bald_library_script
namespace LibraryScriptCases

/-- Whether the script names its format first, and each file with its AS_NEEDED and its GROUP. -/
def files (script : Std.Str) : Option (Option (Bool × List (String × Bool × Nat))) :=
  match (read script).match with
  | .ok r => some (r.map fun (format,entries) => (format,entries.val.map fun e =>
      (String.ofList (((script.val.drop e.name.start.val).take (e.name.end.val - e.name.start.val)).map (Char.ofNat ·.val)),e.as_needed,e.group.val)))
  | _ => none

def ScriptNeeded := files (toStr "OUTPUT_FORMAT(elf64-x86-64) GROUP ( /lib/c.so.6 AS_NEEDED ( /lib/ld.so ) c.a )")
def ScriptGroup := files (toStr "GROUP(a.o) INPUT(b.o) GROUP(-lm)")
def ScriptComment := files (toStr "/* a */INPUT(b.o)")
def ScriptEmpty := files (toStr "INPUT() INPUT(b.o)")
def ScriptName := files (toStr "INPUT(A)")

end LibraryScriptCases
