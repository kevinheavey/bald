import LayoutDynInputs
/-! One file of whose five words the loader fills only two. The words name a local symbol of a dropped section, a local and a global thread-local variable, a global
symbol of an excluded section and a name that no input has. -/
open Aeneas Aeneas.Std Result bald_layout_dyn_inputs
-- The fields of an object are found one by one.
set_option linter.unusedTactic false
namespace SiteExample
open bald_input_types (ObjectFile SectionRelocationId)
open bald_layout_placement (Placement)

inductive World : Type
instance : Foreign World := by constructor <;> exact Unit

def row (symbol : Std.U64) : bald_elf_abi.Rela := ⟨0#u64,symbol,0#i64⟩
/-- A relocation of type R_X86_64_64 for each symbol from 1 to 5. -/
def rows : Slice bald_elf_abi.Rela := .from [row 0x100000001#u64,row 0x200000001#u64,row 0x300000001#u64,row 0x400000001#u64,row 0x500000001#u64] (by simp; scalar_tac)

instance : ForeignCalls World := ⟨fun _ _ => ok (.Ok (.Full rows)),fun _ => ok none,fun _ _ => ok (() : Unit),fun _ _ => fail .panic,fun _ _ _ _ _ _ => fail .panic,fun _ _ _ _ _ => fail .panic,fun _ _ _ _ => fail .panic⟩

/-- Nothing that the names don't use. -/
def rest : bald_resolve_types.Resolution (σ := World) := by
  repeat' first
  | exact alloc.vec.Vec.new _
  | exact none
  | exact false
  | exact 0#usize
  | exact ⟨[]⟩
  | exact ()
  | constructor!

def bare : ObjectFile (σ := World) := by
  repeat' first
  | exact none
  | exact false
  | exact 0#usize
  | exact 0#u64
  | exact 0#u32
  | exact 0#u16
  | exact 0#u8
  | exact ()
  | exact Array.repeat _ 0#u32
  | exact .from [] (by simp)
  | constructor!

def symbol (info : Std.U8) (section_ : Std.U16) : bald_elf_abi.Sym := ⟨0#u32,info,0#u8,section_,0#u64,0#u64⟩
def header (flags : Std.U64) : bald_elf_abi.Shdr := ⟨0#u32,1#u32,flags,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩

/-- Its section 1 is dropped, 2 has the thread-local variables, and 3 has SHF_EXCLUDE. -/
def file : ObjectFile (σ := World) := { bare with
  e_machine := 62#u16, first_global := 3#usize
  sections := .from [header 0#u64,header 6#u64,header 0x403#u64,header 0x80000002#u64] (by simp; scalar_tac)
  symbols := .from [symbol 0#u8 0#u16,symbol 1#u8 1#u16,symbol 6#u8 2#u16,symbol 0x11#u8 3#u16,symbol 0x16#u8 2#u16,symbol 0x10#u8 0#u16] (by simp; scalar_tac) }

def files : Slice (ObjectFile (σ := World)) := .from [file] (by simp; scalar_tac)

def name_ (d : bald_resolve_types.Definition) (tls : Std.U8) : bald_resolve_types.Global :=
  ⟨(() : Unit),0#u32,d,0#u8,0#u8,0#u8,tls,.None,false,false,0#u8⟩

def names : bald_resolve_types.Resolution (σ := World) := { rest with
  globals := .from [name_ (.Section ⟨0#u32,3#u32⟩) 0#u8,name_ (.Section ⟨0#u32,4#u32⟩) 1#u8,name_ .WeakUndef 0#u8] (by simp; scalar_tac)
  file_globals := .from [.from [0#u32,1#u32,2#u32] (by simp; scalar_tac)] (by simp; scalar_tac) }

def gone : Placement := ⟨bald_layout_placement.DROPPED,0#u64⟩
def here : Placement := ⟨0xffffffff#u32,0#u64⟩
def places : Slice Placement := .from [here,gone,here,gone] (by simp; scalar_tac)
def folded : bald_folded_sections.FoldedSections := ⟨.new _,.new _,false⟩
def flags : Slice Std.U8 := .from [0#u8,0#u8,0#u8] (by simp; scalar_tac)

def site (n : Std.U32) : SectionRelocationId := ⟨2#u32,n⟩
def sites : alloc.vec.Vec SectionRelocationId := .from [site 0#u32,site 1#u32,site 2#u32,site 3#u32,site 4#u32] (by simp; scalar_tac)

/-- The same file, but its section 2 has no contents. -/
def hollow : ObjectFile (σ := World) := { file with sections := .from [header 0#u64,header 0#u64,{ header 6#u64 with sh_type := 8#u32 },header 0#u64] (by simp; scalar_tac) }
/-- The notes of a file whose second word is in section 1. -/
def noted : bald_reloc_scan.ScanResult :=
  ⟨none,.new _,none,false,false,false,.new _,none,.new _,.from [site 0#u32,⟨1#u32,1#u32⟩,site 2#u32] (by simp; scalar_tac),false,false,0#u8,false,false,.new _,none⟩
end SiteExample
