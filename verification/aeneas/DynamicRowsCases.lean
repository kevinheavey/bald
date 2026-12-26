import OutputDynEntry
import TablesStage

/-! The type of an IFUNC in a library, for a program that uses it, and whether a script's symbol has an offset as its value. Then a small library, and
whether Bald's rows for its symbols meet the conditions of the claim about dynamic tables. -/
open Aeneas Aeneas.Std Result
open bald_output_dyn_entry
open bald_resolve_types (Global)
open SystemLink.Stages (LoadedTables)
namespace DynamicRowsCases
set_option maxRecDepth 8192

/-- It is a function there. -/
def ImportKind : Option Nat := match (bald_output_dyn_entry.undefined_type 10#u8 0#u16).match with
  | .ok kind => some kind.val
  | _ => none

/-- A thread-local symbol does. -/
def ScriptThread : Option Bool :=
  match (bald_output_dyn_entry.Records.linker_value.closure.Insts.CoreOpsFunctionFnOnceTuplePairU8ScriptSectionBool.call_once ()
    (6#u8,.Absolute)).match with
  | .ok yes => some yes
  | _ => none

/-- A world in which addresses look up themselves and no symbol is an alias. -/
inductive World : Type

instance kinds : Foreign World := by constructor <;> first | exact Unit | exact fun _ => Unit

instance : Calls World where
  function0 _ := ok (.from [] (by simp))
  function1 _ _ _ := ok none
  function2 n := ok n
  function3 _ value _ _ _ _ := ok value
  function4 text _ := ok text
  function5 _ _ := ok none
  function6 _ _ _ := ok 1#u8

/-- Nothing in every table. -/
macro "blank" : tactic => `(tactic| repeat' first
  | exact (none : Option _) | exact ([] : List _) | exact false | exact (0#u8) | exact (0#u16) | exact (0#u32) | exact (0#u64) | exact (0#usize) | exact ()
  | exact (Slice.from [] (by simp)) | exact (alloc.vec.Vec.from [] (by simp)) | exact (⟨[]⟩ : std.collections.hash.map.HashMap _ _)
  | exact (⟨[]⟩ : std.collections.hash.set.HashSet _) | constructor!)

def base : Records (σ := World) := by blank
def anyGlobal : Global (σ := World) := by blank
def anyFile : bald_input_types.ObjectFile (σ := World) := by blank
def anySection : bald_layout_merge_types.OutputSection (σ := World) := by blank

/-- One item for a slice. -/
macro "few" "[" xs:term,* "]" : term => `(Slice.from [$xs,*] (by simp; scalar_tac))
local macro "many" "[" xs:term,* "]" : term => `(alloc.vec.Vec.from [$xs,*] (by simp; scalar_tac))

def variable_ : bald_elf_abi.Sym := ⟨0#u32,17#u8,0#u8,1#u16,0#u64,8#u64⟩
def function : bald_elf_abi.Sym := ⟨0#u32,26#u8,0#u8,1#u16,16#u64,4#u64⟩

def object : bald_input_types.ObjectFile (σ := World) := { anyFile with symbols := few [variable_,function] }
def called : Global (σ := World) := { anyGlobal with «def» := .Section ⟨0#u32,1#u32⟩ }

def record : Records (σ := World) := { base with
  files := few [object]
  resolution := { base.resolution with
    globals := many [{ anyGlobal with «def» := .Section ⟨0#u32,0#u32⟩ },called,
      { anyGlobal with «def» := .Dynamic 0#u32 2#u8 4#u64 false },{ anyGlobal with «def» := .LinkerDefined }]
    values := many [4096#u64,4112#u64,0#u64,4096#u64] }
  layout := { base.layout with
    dynamic := { base.layout.dynamic with shared := true }
    sections := { base.layout.sections with
      placements := many [few [⟨0#u32,0#u64⟩,⟨4294967295#u32,0#u64⟩]]
      outsecs := many [{ anySection with addr := 4096#u64, flags := 2#u64 }] } }
  dynamic := { base.dynamic with dynstr := many [0#u8] }
  sec_shndx := few [1#u16]
  by_addr := few [(4096#u64,8192#u64,1#u16)] }

def row (gidx : bald_input_types.GlobalId) : Option (List Nat) :=
  match (Records.entry record gidx 0#u32).match with
  | .ok (.Ok s) => some [s.st_name.val,s.st_info.val,s.st_other.val,s.st_shndx.val,s.st_value.val,s.st_size.val]
  | _ => none

/-- More symbols: a variable of a library with a copy at 8192, one that nothing defines, and the variable again as a weak global. -/
def wide : Records (σ := World) := { record with
  resolution := { record.resolution with
    globals := many [{ anyGlobal with «def» := .Dynamic 1#u32 1#u8 4#u64 false },{ anyGlobal with «def» := .WeakUndef },
      { anyGlobal with «def» := .Section ⟨0#u32,0#u32⟩, rank := 1#u8 },called]
    values := many [0#u64,0#u64,4096#u64,4200#u64] }
  copy_addresses := ⟨[(0#u32,(8192#u64,1#u16,false))]⟩ }

/-- The indirect function has its address from a PLT entry at 4200. -/
def program : Records (σ := World) := { wide with
  layout := { wide.layout with
    dynamic := { wide.layout.dynamic with shared := false }
    synthetic := { wide.layout.synthetic with iplt := { wide.layout.synthetic.iplt with canonical := ⟨[.Global 3#u32]⟩ } } } }

/-- A file with an empty row and this one. The empty row also has the names. -/
def file (s : bald_elf_abi.Sym) : LoadedTables :=
  let row := Relr.octets 4 s.st_name.val ++ [s.st_info.val,s.st_other.val] ++ Relr.octets 2 s.st_shndx.val ++ Relr.octets 8 s.st_value.val ++ Relr.octets 8 s.st_size.val
  ⟨⟨((List.replicate 24 0 ++ row).map UInt8.ofNat).toArray⟩,⟨.x86,3,0,[⟨1,0,0,48,48⟩],[],[],[(5,0),(6,0)],none,[],{},[],[],[]⟩⟩

/-- Whether the row of the symbol meets a condition. -/
def meets (r : Records (σ := World)) (gidx : bald_input_types.GlobalId) (condition : LoadedTables → Bool) : Option Bool :=
  match (Records.entry r gidx 0#u32).match with
  | .ok (.Ok s) => some (condition (file s))
  | _ => none

/-- The place of the name of the second symbol of a list. -/
def ListedName : Option Nat :=
  let r := { record with dynamic := { record.dynamic with dynstr := many [0#u8,0#u8,0#u8], dynsyms := many [3#u32,0#u32], dynsym_name_offs := many [1#u32,2#u32] } }
  match (Records.at r 1#usize).match with
  | .ok (.Ok s) => some s.st_name.val
  | _ => none

/-- The copied variable is at 8192. -/
def CopiedValue := meets wide 0#u32 (·.copies ⟨[],none,false,1,4,8192⟩ 1)

/-- Nobody has to define the other one, which has no address. -/
def UndefinedValue := meets wide 1#u32 (·.asks ⟨[],none,true,0,false⟩ 1)

/-- The symbol of the linker has no type. -/
def LinkerKind := meets record 3#u32 (·.offers ⟨[],none,1,0,0,0,false,4096,true,false⟩ 1)

/-- It is no weak one. -/
def LinkerBinding := LinkerKind

/-- The indirect function is an ordinary one at the PLT entry. -/
def IndirectKind := meets program 3#u32 (·.offers ⟨[],none,1,0,2,4,true,4200,true,false⟩ 1)

/-- The weak global has an ordinary definition. -/
def WeakBinding := meets wide 2#u32 (·.offers ⟨[],none,2,0,1,8,false,4096,true,false⟩ 1)

end DynamicRowsCases
