import InputCacheTypes

/-! A header of a patch, written and read. -/
open Aeneas Aeneas.Std Result bald_input_cache_types.patch_header
namespace PatchHeadCases

def got {α : Type} (r : Result α) : Option α := match r.match with | .ok x => some x | _ => none
def header : PatchBlobHeader :=
  ⟨1#usize,2#usize,3#u64,4#u64,true,false,true,.Riscv64,5#u16,6#usize,7#usize,8#u64,9#usize,10#u64,11#u64,none,12#usize,13#u64,14#u64,15#u64,16#u64,17#u64⟩
def read := got do
  let b ← header.encode
  let h ← PatchBlobHeader.decode b.to_slice
  ok (h.map fun h => (h.symtab_slot_count.val,h.dynsym_slot_count.val,h.eh_shndx.isSome,h.has_dynsym))
def PatchCounts := read
def PatchFlags := read

end PatchHeadCases
