import InputCacheFingerprint

/-! A header of a patch, and a whole blob with one row in each table, written and read. -/
open Aeneas Aeneas.Std Result bald_input_cache_fingerprint bald_input_cache_fingerprint.bald_input_cache_types.patch_header
namespace PatchBlobCases

instance : Foreign Unit := by constructor <;> exact Unit
def magic : Std.Array Std.U8 8#usize := Std.Array.make 8#usize [66#u8,87#u8,73#u8,78#u8,80#u8,82#u8,70#u8,0#u8]
instance : Calls Unit where
  function0 _ _ _ := fail .undef
  function1 _ := fail .undef
  function2 _ := fail .undef
  function3 _ _ := fail .undef
  function4 := ok 64#usize
  function5 := ok 64#usize
  function6 := ok magic
  function7 _ _ := ok (some ())
  function8 _ := fail .undef
  function9 _ _ := fail .undef
  function10 := fail .undef
  function11 _ := fail .undef

def got {α : Type} (r : Result α) : Option α := match r.match with | .ok x => some x | _ => none
def header : PatchBlobHeader :=
  ⟨1#usize,2#usize,3#u64,4#u64,true,false,true,.Riscv64,5#u16,6#usize,7#usize,8#u64,9#usize,10#u64,11#u64,none,12#usize,13#u64,14#u64,15#u64,16#u64,17#u64⟩
def read := got do
  let b ← header.encode
  let h ← PatchBlobHeader.decode b.to_slice
  ok (h.map fun h => (h.symtab_slot_count.val,h.dynsym_slot_count.val,h.eh_shndx.isSome,h.has_dynsym))
def PatchCounts := read
def PatchFlags := read

def vec {α : Type} (l : List α) : alloc.vec.Vec α := alloc.vec.Vec.from (l.take 200) (by have := List.length_take_le 200 l; scalar_tac)
def slice {α : Type} (l : List α) : Slice α := Slice.from (l.take 200) (by have := List.length_take_le 200 l; scalar_tac)

/-- A loaded section with 9 bytes and 3 bytes of records, and an ignored one. -/
def sections : List bald_input_fingerprint.SecFp :=
  [⟨21#u64,22#u64,true,false,false,⟨0#usize,9#usize⟩,some (.File ⟨1#usize,3#usize⟩),true,true,.Hashed⟩,⟨23#u64,24#u64,false,false,false,⟨0#usize,7#usize⟩,none,false,false,.Ignored⟩]
def fingerprint : bald_input_fingerprint.Fingerprint (σ := Unit) :=
  { arch := .X86_64, size_relocations := false, branch_hash := 1#u64, shdr_hash := 2#u64, strtab_hash := 3#u64, masked_symtab_hash := 4#u64, symtab_idx := some 5#u32,
    sym_sizes := vec [31#u32,32#u32,33#u32], eh := some ⟨6#u32,7#u64,vec [⟨41#u32,42#u32⟩]⟩, secs := vec sections, patch_windows := none,
    window_proofs := vec (List.replicate 64 9#u8 ++ [64#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] ++ magic.val), rela_target := vec [], aggregate_hash := 8#u64, tls_shape := 9#u64, notes := 10#u64 }
/-- The section lost a byte in the layout. -/
def input : PatchBlobInputs (σ := Unit) :=
  { fingerprint, jobs := slice [⟨0#u32,51#u64,8#u64⟩], deletions := slice [], symtab_slots := slice [⟨61#u32,62#u32⟩], dynsym_slots := slice [⟨63#u32,64#u32⟩], fde_slots := slice [],
    incremental := true, data := slice [71#u8,72#u8,73#u8,74#u8], has_dynsym := true, symtab_off := 11#u64, dynsym_off := 12#u64, «opaque» := true }

def view : Option (Option (PatchBlobView)) := got do
  let p ← PatchBlobPlan.new input
  match p with
  | none => ok none
  | some p =>
    let (_,e) ← p.encode_into (Slice.from ((List.replicate p.layout.encoded_len.val 0#u8).take 2000) (by have := List.length_take_le 2000 (List.replicate p.layout.encoded_len.val 0#u8); scalar_tac))
    decode_patch_blob (σ := Unit) e
def look {α : Type} (f : PatchBlobView → α) : Option (Option α) := view.map (·.map f)

def PatchSlots := look fun v => v.sym_slots.entries.map fun x => (x.1.val,x.2.val)
def PatchMark := look fun v => v.flags.val.map (·.val)
def PatchFrame := look fun v => v.fdes.val.map fun f => (f.in_off.val,f.len.val)
def PatchRecords := look fun v => v.rela_snap.val.map fun x => (x.1.val,x.2.val,(v.blob.val.drop x.1.val).take x.2.val |>.map (·.val))
def PatchSparse := look fun v => (v.sechash.val.map (·.val),v.winhash.val.map (·.val))
def PatchPlaces := PatchSparse
def PatchProofs := look fun v => (v.blob.val.length,v.window_proofs.entries.val.length)

/-- Where the reader says that the hashes of section 0, the size of symbol 1 and the records of section 0 are. -/
def PlaceHash : Bool := look (fun v => (got (v.hash_field_offsets 0#u32)).join.map fun f => (f.section.map (·.val),f.relocation_window.map (·.val))) == some (some (some (some 128,some 136)))
def PlaceSymbol : Bool := look (fun v => (got (v.symbol_size_field_offset 1#u32)).join.map (·.val)) == some (some (some 164))
def PlaceRecord : Bool := look (fun v => (got (v.relocation_snapshot 0#u32)).join.map (·.offset.val)) == look fun v => v.rela_snap.val.head?.map (·.1.val)

end PatchBlobCases
