import LayoutBinClassify

/-! One section of 10 bytes, of which relaxation deleted 3. -/
open Aeneas Aeneas.Std Result bald_layout_bin_classify
namespace PackedInputCases

/-- `Chunks` keeps the numbers that `place` gets. -/
instance : Foreign (List Nat) :=
  ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,List Nat,Unit,Unit⟩

instance : Calls (List Nat) where
  function0 _ _ := ok none
  function1 _ _ := ok (Slice.new _)
  function2 _ := ok (Slice.new _)
  function3 _ := ok (Slice.new _)
  function4 _ := ok false
  function5 _ _ x _ _ := ok (.Ok (0#usize,0#u64),(),[x.section.sh_type.val,x.flags.val,x.wx.val,UScalar.val (show Std.U64 from x.align),x.advance.val])
  function6 x := ok x
  function7 _ _ _ := ok false
  function8 _ _ := ok 3#u64

def shdr : bald_elf_abi.Shdr := ⟨0#u32,1#u32,518#u64,0#u64,64#u64,10#u64,0#u32,0#u32,16#u64,0#u64⟩

def file : bald_input_types.ObjectFile (σ := List Nat) where
  «name» := toStr ""
  cache_record := none
  data := Slice.new _
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  e_flags := 0#u32
  origin := ()
  name_flags := ()
  section_features := ()
  common_storage := none
  has_deplibs := false
  attributes_section := none
  sections := (Array.make 1#usize [shdr]).to_slice
  shstrtab := Slice.new _
  symbols := Slice.new _
  strtab := Slice.new _
  shndx_ext := Slice.new _
  first_global := 0#usize
  relas := ()
  lazy_relas := Slice.new _
  storage := ()
  alloc_rela_count := 0#usize
  comdat_groups := Slice.new _
  comdat_order := Slice.new _
  comdat_offsets := Array.repeat 17#usize 0#u32
  comdat_bytes := Slice.new _
  gsym_meta := Slice.new _
  sec_name_lens := Slice.new _
  sec_class := Slice.new _
  copied_bytes := 0#u64
  section_sizes := ()
  merge_bytes := 0#u64
  versioned_globals := false
  symbol_features := ()
  has_merge_symbol := false
  may_have_link_order := false
  unknown_alloc_type := false
  nonalloc_relocations := false
  link_order_sections := Slice.new _
  version_codes := Slice.new _
  place_hints := Slice.new _
  decompressed := none

/-- The type, the flags, the flags for the output section, the alignment and the size. -/
def PackedFlags : Option (List Nat) :=
  match (pack_section (σ := List Nat) [] () file ⟨(0#u32 : Std.U32),(0#u32 : Std.U32)⟩ (Slice.new _,none) () false).match with
  | .ok (.Ok _,seen,_) => some seen
  | _ => none

end PackedInputCases
