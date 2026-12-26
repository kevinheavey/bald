import MachoRelocTarget

/-! Small links with a fault in the address of a relocation's target. -/
open Aeneas Aeneas.Std Result bald_macho_reloc_target
namespace MachoTargetCases

def vec {α : Type} (n : Std.Usize) (x : Array α n) : alloc.vec.Vec α := alloc.slice.Slice.into_vec (Array.to_slice x)
def none_ {α : Type} : alloc.vec.Vec α := alloc.vec.Vec.new α

/-- 16 bytes at 0x100 in the object file. -/
def piece (called : Str) (flags : Std.U32) : bald_macho_input.MachoSection :=
  ⟨toStr "__TEXT",called,0x100#u64,0x10#u64,0#u32,0#u32,0#u64,flags,0#u32,none_,none⟩

/-- A file with one section and its symbol: a weak global one, 4 bytes into the section. -/
def file (called : String) (s : bald_macho_input.MachoSection) : bald_macho_input.MachoObject :=
  { copy_hashes := none, «name» := called, data := Array.to_slice (Array.make 1#usize [0#u8]), cputype := 0x100000c#i32, cpusubtype := 0#i32
    flags := 0#u32, layout_order := 0#u32, platform := 1#u8, minimum_os := 0#u32, has_weak_definitions := true, lto_generated := false
    lto_mtime := 0#u32, lto_weak_losers := none, sections := vec 1#usize (Array.make 1#usize [s])
    symbols := vec 1#usize (Array.make 1#usize [⟨0#u32,0x0f#u8,1#u8,0x80#u16,0x104#u64⟩])
    has_indirect_symbols := false, sym_name_lens := .from [] (by simp), sym_name_starts := .from [] (by simp), sym_name_hashes := .from [] (by simp)
    linker_options := none_, optimization_hints := none_
    data_in_code := (0#u32,0#u32), sym_sect := vec 1#usize (Array.make 1#usize [0#u32]), strtab_off := 0#usize, strtab_len := 0#usize
    references := () }

/-- The section is 0x20 bytes into an output section at 0x4000. Its symbol was taken from elsewhere. -/
def link (s : bald_macho_input.MachoSection) : Result RelocTargetContext := do
  let text ← toStr "a.o" |> alloc.string.String.Insts.CoreConvertFromShared0Str.from
  ok { out_secs := Array.to_slice (Array.make 1#usize [⟨text,text,0#u32,0#u32,⟨0x100#u64,0#u64⟩,0x4000#u64,0#u32,false,0#u32,0#u32,none_⟩])
       placements := ⟨⟨Array.to_slice (Array.make 2#usize [0#usize,1#usize]),vec 1#usize (Array.make 1#usize [some ⟨0#u32,0x20#u64⟩])⟩⟩
       objects := Array.to_slice (Array.make 1#usize [file text s])
       object_names := ⟨vec 2#usize (Array.make 2#usize [0#usize,1#usize]),vec 1#usize (Array.make 1#usize [7#u32])⟩
       globals := ⟨vec 8#usize (Array.make 8#usize [0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,1#u32]),
         vec 1#usize (Array.make 1#usize [(7#u32,.Absolute 0x9000#u64)])⟩
       demangle := false }

/-- A record that names the symbol. -/
def symbol : bald_macho_types.RelocationInfo := ⟨0#i32,0x0e000000#u32⟩
/-- A record that names the section. -/
def «section» : bald_macho_types.RelocationInfo := ⟨0#i32,0x06000001#u32⟩

def observed {α : Type} (r : Result α) : Option α := match r.match with | .ok x => some x | _ => none

def MachoTargetOffset : Option Nat := observed do
  let l ← link (piece (toStr "__text") 0#u32)
  let a ← final_addr l.out_secs l.placements l.objects (.Section 0#u32 0#u32 0x104#u64)
  ok a.val
/-- The end of a section of strings. -/
def MachoLiteralEnd : Option Bool := observed do
  let l ← link (piece (toStr "__cstring") 2#u32)
  let r ← check_literal_target l.objects 0#u32 «section» 0x110#i128
  match r with
  | .Ok _ => ok true
  | .Err _ => ok false
def MachoOwnCopy : Option Nat := observed do
  let l ← link (piece (toStr "__eh_frame") 0#u32)
  let r ← difference_ends l 0#u32 (piece (toStr "__eh_frame") 0#u32) «section» symbol
  match r with
  | .Ok e => ok e.to.val
  | .Err _ => ok 0

end MachoTargetCases
