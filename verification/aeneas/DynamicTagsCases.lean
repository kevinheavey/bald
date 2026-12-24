import OutputDynTags

/-! The dynamic section of a small program for x86-64. Section `n` is at 100n and has 10n bytes. -/
open Aeneas Aeneas.Std Result
open bald_output_dyn_tags
namespace DynamicTagsCases

private def vec {α : Type} (l : List α) (small : l.length ≤ 1000 := by decide) : alloc.vec.Vec α := .from l (by scalar_tac)

private def place (n : Nat) (small : n < 100 := by decide) : bald_layout_merge_types.OutputSection :=
  { «name» := .new _, flags := 3#u64, sh_type := 1#u32, script_command := none, align := 1#u64, size := U64.ofNat (10*n) (by scalar_tac),
    entsize := 0#u64, addr := U64.ofNat (100*n) (by scalar_tac), lma := 0#u64, offset := 0#u64, rank := 0#u16, mbind_node := 0#u16, inputs := 0#u8,
    script_name_primary := false, backend_metadata := 0#u8, script_input_policy := 0#u8 }

private def sections : Slice bald_layout_merge_types.OutputSection :=
  .from [place 0,place 1,place 2,place 3,place 4,place 5,place 6,place 7,place 8,place 9] (by simp; scalar_tac)

private def metadata : bald_layout_types.DynamicMetadata where
  gnu_hidden_calls := none
  gnu_local_calls := vec []
  recovered_direct := none
  no_combreloc := false
  script_dso_definitions := vec []
  lld := false
  arch := .X86_64
  shared := false
  preemptible := .Sparse ⟨[]⟩
  plt_syms := vec []
  plt_map := ⟨[]⟩
  canonical_plts := .Sparse ⟨[]⟩
  glob_dat := vec []
  copies := vec []
  exports := vec []
  abs_imports := vec []
  dynsyms := vec []
  sparc_registers := vec []
  unaligned_base := none
  dynsym_undef_overrides := ⟨[]⟩
  dynsym_hashes := vec []
  dynsym_map := .Sparse ⟨[]⟩
  dynstr := vec [0#u8,65#u8,0#u8]
  dynsym_name_offs := vec []
  needed_off := vec [11#u32,12#u32]
  copy_aliases := vec []
  soname_off := none
  runpath_off := some 13#u32
  legacy_rpath := false
  audit_off := none
  depaudit_off := none
  filter_offs := vec []
  auxiliary_offs := vec []
  gnu_hash_symoffset := 1#u32
  gnu_hash_nexports := 0#u32
  versym := vec []
  verneeds := vec [⟨11#u32,vec []⟩]
  verdefs := vec []
  ppc64_multi_toc := false

private def layout : bald_layout_types.DynamicLayout where
  tlsdesc := none
  dt_flags := 24#u64
  dt_flags_1 := 1#u64
  gnu_flags_1 := 0#u64
  relacount := 0#u64
  address_dependent := ()
  ifunc_textrel := false
  android_reloc_count := 0#u64
  interp_sec := none
  interp_phdr := none
  dynsym_sec := 1#u32
  dynstr_sec := 2#u32
  hash_sec := none
  gnu_hash_sec := some 3#u32
  rela_dyn_sec := some 4#u32
  input_relocations := none
  relr_dyn_sec := none
  rela_plt_sec := some 5#u32
  plt := .Reserved 6#u32
  dynamic_sec := 0#u32
  init_symbol := none
  fini_symbol := none
  init_array_sec := some 7#u32
  fini_array_sec := none
  preinit_array_sec := none
  gnu_version_sec := some 8#u32
  gnu_version_r_sec := some 9#u32
  gnu_version_d_sec := none
  dyn_count := 30#u64
  memtag := none
  memtag_globals := none
  auth_relr := none

private def rows : List (Int × Nat) :=
  match (bald_output_dyn_tags.entries .X86_64 sections false false (some 77#u64) (some 78#u64) ⟨⟨metadata,layout⟩,0#u64,3#u64,none,none,false,none⟩).match with
  | .ok (.Ok v) => v.val.map fun d => (d.d_tag.val,d.d_val.val)
  | _ => []

private def about (tags : List Int) : List (Int × Nat) := rows.filter (tags.contains ·.1)

/-- The libraries and the search path. -/
def TagNames : List (Int × Nat) := about [1,15,29]

/-- The strings, the symbols and the size of a symbol. -/
def TagSymbols : List (Int × Nat) := about [5,6,10,11]

/-- The functions that the loader calls. -/
def TagHooks : List (Int × Nat) := about [12,13,25,27]

/-- The relocations, and how many come first that only add the load address. -/
def TagRelocations : List (Int × Nat) := about [7,8,9,0x6ffffff9]

/-- The relocations of the PLT and the start of its slots. -/
def TagPlt : List (Int × Nat) := about [2,3,20,23]

/-- The versions. -/
def TagVersions : List (Int × Nat) := about [0x6ffffff0,0x6ffffffe,0x6fffffff]

/-- The flags. -/
def TagFlags : List (Int × Nat) := about [24,30,0x6ffffffb]

/-- How many entries there are, and how many of them end the list. -/
def TagEnd : Nat × Nat := (rows.length,(about [0]).length)

end DynamicTagsCases
