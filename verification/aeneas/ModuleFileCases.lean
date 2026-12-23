import PeDefinitionTypes

/-! Observations of module-definition files. -/
open Aeneas Aeneas.Std Result bald_pe_definition_types
namespace ModuleFileCases

def shown : Option (Std.U64 × Option Std.U64) → Option (Nat × Option Nat) := Option.map fun (r,c) => (r.val,c.map (·.val))

/-- lld-link keeps the reserve for a zero, and takes the commit. -/
def SizeZero : Option (Nat × Nat) :=
  match (override_sizes (some (0#u64,some 8#u64)) 5#u64 6#u64 false).match with
  | .ok (r,c) => some (r.val,c.val)
  | _ => none

/-- The size in the image after a file with a commit and one without. -/
def SizeInherited :=
  match (do
    let s ← DefinitionSize.merge (.WithCommit 1#u64 2#u64) (.Reserve 3#u64)
    ok (← DefinitionSize.declared s,← DefinitionSize.image s)).match with
  | .ok (a,b) => some (shown a,shown b)
  | _ => none

def text (l : List Std.U8) (short : l.length ≤ Std.Usize.max) : bstr.bstring.BString := ⟨.from l short⟩

def file (l : List Std.U8) (short : l.length ≤ Std.Usize.max) (library : Bool) : ModuleDefinition :=
  ⟨some (text l short),library,none,.Absent,.Absent,none,none,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,
    alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩

/-- The kind of file goes with its name. -/
def FileKind : Option Bool :=
  match (ModuleDefinition.merge (file [97#u8] (by simp; scalar_tac) false) (file [98#u8] (by simp; scalar_tac) true)).match with
  | .ok d => some d.library
  | _ => none

def bytes (r : Result (Option bstr.bstring.BString)) : Option (Option (List Nat)) :=
  match r.match with
  | .ok b => some (b.map fun b => b.bytes.val.map (·.val))
  | _ => none

/-- `d.x/n`: the dot is in the directory. -/
def NameDot := bytes (ModuleDefinition.output_name (file [100#u8,46#u8,120#u8,47#u8,110#u8] (by simp; scalar_tac) true))
/-- `a\b` for GNU ld, as a program. -/
def NameSlash := bytes (ModuleDefinition.image_name (file [97#u8,92#u8,98#u8] (by simp; scalar_tac) false) true true)
/-- The same for lld-link, which goes by what it links. -/
def NameDriver := bytes (ModuleDefinition.image_name (file [97#u8,92#u8,98#u8] (by simp; scalar_tac) false) false true)

end ModuleFileCases
