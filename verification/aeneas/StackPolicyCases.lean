import ElfStackPolicy

/-! Four files of which three take part, and a file with one section. -/
open Aeneas Aeneas.Std Result
open bald_elf_stack_policy
namespace StackPolicyCases

instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

private def notes : core.iter.traits.iterator.Iterator (List Note) Note where
  next := fun xs => ok (xs.head?,xs.tail)

/-- Absent, not executable or executable, and the reported file. -/
private def shown : Verdict → Nat × Option Nat
  | .Absent => (0,none)
  | .NonExecutable => (1,none)
  | .Executable m => (3,m.map (·.val))

/-- Two missing notes around a plain one, after which a file takes no part. -/
def StackLast : Option (Nat × Option Nat) :=
  match (verdict notes [.Missing,.Plain,.Excluded,.Missing] true 0#u64).match with
  | .ok v => some (shown v)
  | _ => none

private def none_ {T : Type} : Slice T := .from [] (by simp)

/-- An object with an executable note, which may only hold COMMON storage. -/
private def file (common : Bool) : bald_input_types.ObjectFile where
  «name» := none_
  cache_record := none
  data := none_
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  e_flags := 0#u32
  origin := ()
  name_flags := 0#u8
  section_features := 0x300#u16
  common_storage := if common then some ⟨⟨1#u32,by decide⟩⟩ else none
  has_deplibs := false
  attributes_section := none
  sections := .from [⟨0#u32,1#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩] (by simp; scalar_tac)
  shstrtab := none_
  symbols := none_
  strtab := none_
  shndx_ext := none_
  first_global := 0#usize
  local_frames := none
  relas := ()
  lazy_relas := none_
  storage := ()
  alloc_rela_count := 0#usize
  comdat_groups := none_
  comdat_order := none_
  comdat_offsets := Array.repeat 17#usize 0#u32
  comdat_bytes := none_
  gsym_meta := none_
  sec_name_lens := none_
  sec_class := none_
  copied_bytes := 0#u64
  section_sizes := ()
  merge_bytes := 0#u64
  versioned_globals := false
  symbol_features := ()
  has_merge_symbol := false
  may_have_link_order := false
  unknown_alloc_type := false
  nonalloc_relocations := false
  link_order_sections := none_
  version_codes := none_
  place_hints := none_
  decompressed := none

private def said : Note → Nat
  | .Excluded => 0 | .Missing => 1 | .Executable => 2 | .Plain => 3

def StackCommon : Option (List Nat) :=
  match (do let a ← note (file false); let b ← note (file true); ok [said a,said b]).match with
  | .ok ns => some ns
  | _ => none

/-- Whether x86-64, AArch64 and RISC-V files need a note. -/
def StackMachine : Option (List Bool) :=
  match (do let a ← default_execstack 62#u16; let b ← default_execstack 183#u16; let c ← default_execstack 243#u16; ok [a,b,c]).match with
  | .ok bs => some bs
  | _ => none

end StackPolicyCases
