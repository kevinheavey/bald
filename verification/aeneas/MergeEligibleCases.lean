import MergeEligibility

/-! Sections at the limits of what can be merged. -/
open Aeneas Aeneas.Std Result bald_merge_eligibility
namespace MergeEligibleCases

def merges (flags align unit : Std.U64) (data : Slice Std.U8) (relocated : Bool := false) : Option Bool :=
  let s : bald_elf_abi.Shdr :=
    { sh_name := 0#u32, sh_type := 1#u32, sh_flags := flags, sh_addr := 0#u64, sh_offset := 0#u64,
      sh_size := 0#u64, sh_link := 0#u32, sh_info := 0#u32, sh_addralign := align, sh_entsize := unit }
  match (is_mergeable s data relocated).match with
  | .ok b => some b
  | _ => none

def open_ := Array.to_slice (Array.make 4#usize [97#u8,98#u8,0#u8,99#u8])
def closed := Array.to_slice (Array.make 4#usize [97#u8,98#u8,0#u8,0#u8])
def MergeStrings := merges 0x32#u64 1#u64 1#u64 closed
def MergeWritable := merges 0x33#u64 1#u64 1#u64 closed
def MergeOrdered := merges 0xb2#u64 1#u64 1#u64 closed
def MergeRelocated := merges 0x12#u64 4#u64 4#u64 closed true
def MergeOpen := merges 0x32#u64 1#u64 1#u64 open_
def MergeWide := merges 0x32#u64 2#u64 2#u64 closed
def MergeUneven := merges 0x12#u64 1#u64 3#u64 closed
def MergeStride := merges 0x12#u64 8#u64 2#u64 closed
def MergePower := merges 0x12#u64 12#u64 4#u64 closed

end MergeEligibleCases
