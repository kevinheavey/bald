import InputFacts

/-! One function `f` in `.text.f` beside another section. -/
open Aeneas Aeneas.Std Result bald_input_facts
namespace StandaloneShapeCases

def row (kind : Std.U32) (flags size : Std.U64) (at_ : Std.U32) : bald_elf_abi.Shdr :=
  { sh_name := at_, sh_type := kind, sh_flags := flags, sh_addr := 0#u64, sh_offset := 0#u64, sh_size := size,
    sh_link := 0#u32, sh_info := 0#u32, sh_addralign := 1#u64, sh_entsize := 0#u64 }

def dotText := Array.to_slice (Array.make 7#usize [46#u8,116#u8,101#u8,120#u8,116#u8,46#u8,102#u8])
def dotData := Array.to_slice (Array.make 5#usize [46#u8,100#u8,97#u8,116#u8,97#u8])

def named : core.ops.function.Fn Unit (Std.Usize × bald_elf_abi.Shdr) (Slice Std.U8) :=
  let get := fun (p : Std.Usize × bald_elf_abi.Shdr) => if p.2.sh_name = 1#u32 then dotText else dotData
  ⟨⟨⟨fun _ p => ok (get p)⟩,fun _ p => ok (get p,())⟩,fun _ p => ok (get p)⟩

/-- Whether the function is alone when its symbol and the other section are these. -/
def alone (info other : Std.U8) (letter : Std.U8) (flags : Std.U64) (extra : bald_elf_abi.Shdr) : Option Bool :=
  let sym : bald_elf_abi.Sym := { st_name := 0#u32, st_info := info, st_other := other, st_shndx := 1#u16, st_value := 0#u64, st_size := 8#u64 }
  match (symbol_features.standalone_function named sym (Array.to_slice (Array.make 1#usize [letter]))
      (Array.to_slice (Array.make 3#usize [row 0#u32 0#u64 0#u64 0#u32,row 1#u32 flags 8#u64 1#u32,extra])) ()).match with
  | .ok b => some b
  | _ => none

def debug := row 1#u32 0#u64 8#u64 2#u32
def FunctionVersion := alone 18#u8 0#u8 64#u8 6#u64 debug
def FunctionLocal := alone 2#u8 0#u8 102#u8 6#u64 debug
def FunctionHidden := alone 18#u8 2#u8 102#u8 6#u64 debug
def FunctionWritable := alone 18#u8 0#u8 102#u8 7#u64 debug
def FunctionData := alone 18#u8 0#u8 102#u8 6#u64 (row 1#u32 3#u64 8#u64 2#u32)
def FunctionGroup := alone 18#u8 0#u8 102#u8 6#u64 (row 17#u32 0#u64 8#u64 2#u32)

end StandaloneShapeCases
