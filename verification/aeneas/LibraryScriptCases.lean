import LibraryScript

/-! Read a few small library scripts. -/
open Aeneas Aeneas.Std Result
open bald_library_script
namespace LibraryScriptCases

def spelled (script : Std.Str) (w : Word) : String :=
  String.ofList (((script.val.drop w.start.val).take (w.end.val - w.start.val)).map (Char.ofNat ·.val))

def shown (script : Std.Str) : Item → String
  | .Group => "group"
  | .File e => s!"file {spelled script e.name} {e.quoted} {e.as_needed} {e.grouped}"
  | .Format none => "format"
  | .Format (some (a,b)) => s!"format {spelled script a} {spelled script b}"
  | .Arch => "arch"
  | .Target => "target"
  | .Dir w => s!"dir {spelled script w}"
  | .Include w => s!"include {spelled script w}"

/-- What the script says. Each file comes with its quotes, its AS_NEEDED and whether a GROUP holds it. -/
def items (script : Std.Str) : Option (Option (List String)) :=
  match (read script).match with
  | .ok r => some (r.map fun s => s.val.map (shown script))
  | _ => none

def ScriptNeeded := items (toStr "OUTPUT_FORMAT(elf64-x86-64) GROUP ( /lib/c.so.6 AS_NEEDED ( /lib/ld.so ) c.a )")
def ScriptGroup := items (toStr "GROUP(a.o) INPUT(b.o); GROUP(-lm)")
def ScriptComment := items (toStr "/* a */INPUT(b.o)")
def ScriptEmpty := items (toStr "INPUT() INPUT(b.o)")
def ScriptName := items (toStr "INPUT(1)")
def ScriptQuote := items (toStr "INPUT(\"-l b\")")
def ScriptComma := items (toStr "INPUT(a.o , b.o)")
def ScriptGlued := items (toStr "INPUT(a.o,b.o)")
def ScriptFormat := items (toStr "INPUT(a.o) OUTPUT_FORMAT(\"elf64-x86-64\", x , y)")
def ScriptDir := items (toStr "SEARCH_DIR(\"1x\") INPUT(b.o)")
def ScriptInclude := items (toStr "TARGET(elf64-x86-64) INCLUDE \"a b\"; OUTPUT_ARCH(i386:x86-64)")
def ScriptAssert := items (toStr "ASSERT(0, \"no\") INPUT(b.o)")

/-- Keeps the parts, and finds the same script for each INCLUDE. -/
def keeper : Gather (List String) Unit where
  take out _ script item := ok (.Ok (),out ++ [shown script item])
  «include» out _ _ :=
    let inner : Std.Str := toStr "INPUT(in.o)"
    ok (some (alloc.vec.Vec.from inner.val inner.property,()),out)

/-- The parts of the script and of those that it includes. -/
def parts (script : Std.Str) : Option (Option (List String)) :=
  match (gather keeper [] script).match with
  | .ok (.Ok _,out) => some (some out)
  | .ok (.Err _,_) => some none
  | _ => none

def GatherOrder := parts (toStr "INCLUDE x INPUT(b.o)")
def GatherFiles := parts (toStr "INPUT(b.o) INCLUDE x")

/-- What Bald's reader keeps of a script: the files with the numbers of their groups, and the directories. -/
def kept (script : Std.Str) : Option (List (String × Nat) × List String) :=
  let disk : parts.Files (List String) :=
    ⟨fun g s => ok (g ++ [String.ofList (s.val.map (Char.ofNat ·.val))]),fun g _ => ok (none,g)⟩
  match (do
    let r ← parts.Reader.new disk []
    gather (parts.Reader.Insts.Bald_library_scriptGatherUsize disk) r script).match with
  | .ok (.Ok _,r) => some (r.parts.files.val.map fun f => (f.name,f.group.val),r.files)
  | _ => none

def ReaderGroup := kept (toStr "GROUP(a.o) INPUT(b.o) GROUP(c.o)")
def ReaderDir := kept (toStr "SEARCH_DIR(d) INPUT(b.o)")

end LibraryScriptCases
