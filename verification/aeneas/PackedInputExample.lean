import PackedInput

/-! The `.text` of a small object: `pack_section` hands it to `place` as its header describes it. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_classify
open bald_layout_bin_chunks (PackedClass)
namespace PackedInputExample

/-- `place` puts every section at the start of the first run. Relaxation deleted nothing. -/
inductive World : Type
instance : Foreign World := by constructor <;> first | exact Unit | exact fun _ => Unit
set_option linter.unusedTactic false in
@[instance_reducible] def nothing : Calls World := by
  constructor
  all_goals intros
  all_goals exact fail .panic
instance : Calls World := { nothing with
  function16 _ := ok false
  function17 l c _ _ _ := ok (.Ok (0#usize,0#u64),l,c)
  function33 _ _ := ok 0#u64 }

def text : Slice Std.U8 := .from [46#u8,116#u8,101#u8,120#u8,116#u8] (by simp; scalar_tac)

def none_ {α : Type} : Slice α := Slice.from [] (by simp)

/-- Its only section is code of 16 bytes, aligned to 4. -/
def object : bald_input_types.ObjectFile where
  «name» := toStr ""
  cache_record := none
  data := none_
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
  sections := Slice.from [⟨0#u32,1#u32,6#u64,0#u64,0#u64,16#u64,0#u32,0#u32,4#u64,0#u64⟩] (by simp; scalar_tac)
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

theorem example_packed : ∃ c id, pack_section () () object ⟨0#u32,0#u32⟩ (text,none) () false = ok (.Ok c,(),()) ∧ id.val = 0 ∧ PackedClass.new (.Normal id 0#u64) = ok c := by
  obtain ⟨size,wx,seen,-,-,then_⟩ := PackedInput.packed_exact (chunks := ()) (lookup := ()) (obj := object) (sec := ⟨0#u32,0#u32⟩) (title := text) (rank := none) (gone := ())
    (lld := false) (h := ⟨0#u32,1#u32,6#u64,0#u64,0#u64,16#u64,0#u32,0#u32,4#u64,0#u64⟩) (n := 0#u64) (a := 4#u64) rfl (fun h => (by cases h)) (by simp [object]) rfl rfl rfl (by decide) (by decide) ⟨2,by decide,rfl⟩
  exact then_ 0#usize 0#u64 () () (by decide) rfl

#print axioms example_packed
end PackedInputExample
