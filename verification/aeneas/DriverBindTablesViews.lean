import DriverProductionCarry
import DriverRawGroupsResolution
import BindObjects

/-! Both resolution translations hide parts of the parser's ObjectFile.
Use the kept parser representations for these slots, including the storage
and deferred relocations. RelaTables is the actual materialized table. -/
open Aeneas Aeneas.Std Result bald_input_parse
namespace LinkReference.Equivalence.DriverBindTables
open DriverProductionCarry (Kept across)
variable {σ : Type} [Foreign σ]

instance comdatWorld : bald_resolve_comdat.Foreign (Kept σ) where
  type0 := bald_input_decompress.sections.Overrides
  type1 := bald_input_facts.section_sizes.SectionSizes
  type2 := bald_input_facts.symbol_features.SymbolFeatures
  type3 := bald_input_relocations.lazy.LazyRelocations (σ := σ)
  type4 := bald_output_apply_types.bald_input_relocations.RelaTables
  type5 := bald_input_storage.LinkStorage (σ := σ)
  type6 := bald_section_class.features.NameFlags
  type7 := bald_section_class.features.SectionFeatures

/-- The two foreign operations model the GNU/LLD bits of has_excluded
and ShortBytes::new's u32 length check. The mask and header proofs work
for either value of the exclusion summary. -/
instance walkWorld : bald_resolve_walk.Foreign (Kept σ) where
  type0 := Slice Std.U8
  type1 := bald_input_decompress.sections.Overrides
  type2 := bald_input_facts.section_sizes.SectionSizes
  type3 := bald_input_facts.symbol_features.SymbolFeatures
  type4 := bald_input_relocations.lazy.LazyRelocations (σ := σ)
  type5 := bald_output_apply_types.bald_input_relocations.RelaTables
  type6 := bald_input_storage.LinkStorage (σ := σ)
  type7 := bald_section_class.SectionClass
  type8 := bald_section_class.features.NameFlags
  type9 := bald_section_class.features.SectionFeatures
  function0 x lld := ok (x.val.testBit (if lld then 1 else 0))
  function1 s := if s.val.length ≤ Std.U32.max then ok s else fail .panic

abbrev Object (σ : Type) [Foreign σ] := BaldStage.Parsed (Kept σ)
abbrev GroupFile (σ : Type) [Foreign σ] := bald_resolve_comdat.bald_input_types.ObjectFile (σ := Kept σ)
abbrev WalkFile (σ : Type) [Foreign σ] := bald_resolve_walk.bald_input_types.ObjectFile (σ := Kept σ)

def groupFile (u : Object σ) : GroupFile σ :=
  let a := u.file
  {
    «name» := a.name
    cache_record := a.cache_record
    data := a.data
    e_machine := a.e_machine
    elf32 := a.elf32
    big_endian := a.big_endian
    e_flags := a.e_flags
    origin := ⟨a.origin.archive_name_len,a.origin.rank,a.origin.extraction_order⟩
    name_flags := a.name_flags
    section_features := a.section_features
    common_storage := a.common_storage
    has_deplibs := a.has_deplibs
    attributes_section := a.attributes_section
    sections := across (fun h => ⟨h.sh_name,h.sh_type,h.sh_flags,h.sh_addr,h.sh_offset,h.sh_size,
      h.sh_link,h.sh_info,h.sh_addralign,h.sh_entsize⟩) a.sections
    shstrtab := a.shstrtab
    symbols := across (fun s => ⟨s.st_name,s.st_info,s.st_other,s.st_shndx,s.st_value,s.st_size⟩) a.symbols
    strtab := a.strtab
    shndx_ext := a.shndx_ext
    first_global := a.first_global
    local_frames := a.local_frames.map fun r =>
      ⟨r.bounds,r.cie,r.kind,r.rows,across (fun h => ⟨h.sh_name,h.sh_type,h.sh_flags,h.sh_addr,h.sh_offset,h.sh_size,
      h.sh_link,h.sh_info,h.sh_addralign,h.sh_entsize⟩) r.headers,r.section,r.data,
        across (fun s => ⟨s.st_name,s.st_info,s.st_other,s.st_shndx,s.st_value,s.st_size⟩) r.symbols,r.first_global,r.relas⟩
    relas := a.relas
    lazy_relas := a.lazy_relas
    storage := a.storage
    alloc_rela_count := a.alloc_rela_count
    comdat_groups := across (fun g => ⟨g.confirm,g.members,g.sig_len,g.shard,g.comdat⟩) a.comdat_groups
    comdat_order := a.comdat_order
    comdat_offsets := a.comdat_offsets
    comdat_bytes := a.comdat_bytes
    gsym_meta := across (fun m => ⟨m.len,m.flags,m.h,m.c⟩) a.gsym_meta
    sec_name_lens := a.sec_name_lens
    sec_class := a.sec_class
    copied_bytes := a.copied_bytes
    section_sizes := a.section_sizes
    merge_bytes := a.merge_bytes
    versioned_globals := a.versioned_globals
    symbol_features := a.symbol_features
    has_merge_symbol := a.has_merge_symbol
    may_have_link_order := a.may_have_link_order
    unknown_alloc_type := a.unknown_alloc_type
    nonalloc_relocations := a.nonalloc_relocations
    link_order_sections := a.link_order_sections
    version_codes := a.version_codes
    place_hints := a.place_hints
    decompressed := a.decompressed }

def walkFile (u : Object σ) : WalkFile σ :=
  let a := u.file
  {
    «name» := a.name
    cache_record := a.cache_record
    data := a.data
    e_machine := a.e_machine
    elf32 := a.elf32
    big_endian := a.big_endian
    e_flags := a.e_flags
    origin := ⟨a.origin.archive_name_len,a.origin.rank,a.origin.extraction_order⟩
    name_flags := a.name_flags
    section_features := a.section_features
    common_storage := a.common_storage
    has_deplibs := a.has_deplibs
    attributes_section := a.attributes_section
    sections := across (fun h => ⟨h.sh_name,h.sh_type,h.sh_flags,h.sh_addr,h.sh_offset,h.sh_size,
      h.sh_link,h.sh_info,h.sh_addralign,h.sh_entsize⟩) a.sections
    shstrtab := a.shstrtab
    symbols := across (fun s => ⟨s.st_name,s.st_info,s.st_other,s.st_shndx,s.st_value,s.st_size⟩) a.symbols
    strtab := a.strtab
    shndx_ext := a.shndx_ext
    first_global := a.first_global
    local_frames := a.local_frames.map fun r =>
      ⟨r.bounds,r.cie,r.kind,r.rows,across (fun h => ⟨h.sh_name,h.sh_type,h.sh_flags,h.sh_addr,h.sh_offset,h.sh_size,
      h.sh_link,h.sh_info,h.sh_addralign,h.sh_entsize⟩) r.headers,r.section,r.data,
        across (fun s => ⟨s.st_name,s.st_info,s.st_other,s.st_shndx,s.st_value,s.st_size⟩) r.symbols,r.first_global,r.relas⟩
    relas := a.relas
    lazy_relas := a.lazy_relas
    storage := a.storage
    alloc_rela_count := a.alloc_rela_count
    comdat_groups := across (fun g => ⟨g.confirm,g.members,g.sig_len,g.shard,g.comdat⟩) a.comdat_groups
    comdat_order := a.comdat_order
    comdat_offsets := a.comdat_offsets
    comdat_bytes := a.comdat_bytes
    gsym_meta := across (fun m => ⟨m.len,m.flags,m.h,m.c⟩) a.gsym_meta
    sec_name_lens := a.sec_name_lens
    sec_class := a.sec_class
    copied_bytes := a.copied_bytes
    section_sizes := a.section_sizes
    merge_bytes := a.merge_bytes
    versioned_globals := a.versioned_globals
    symbol_features := a.symbol_features
    has_merge_symbol := a.has_merge_symbol
    may_have_link_order := a.may_have_link_order
    unknown_alloc_type := a.unknown_alloc_type
    nonalloc_relocations := a.nonalloc_relocations
    link_order_sections := a.link_order_sections
    version_codes := a.version_codes
    place_hints := a.place_hints
    decompressed := a.decompressed }

theorem groups (u : Object σ) : DriverRawGroups.GroupCopy u (groupFile u) := by
  refine ⟨?_,rfl,rfl⟩
  simp [groupFile,across,List.map_map,Function.comp_def,bald_resolve_comdat.grouped]

theorem flags (u : Object σ) : DriverRawGroups.FlagCopy u (walkFile u) := by
  simp [DriverRawGroups.FlagCopy,walkFile,across,List.map_map,Function.comp_def]

theorem symbols (u : Object σ) : bald_resolve_walk.Carried (walkFile u) u.file := by
  refine ⟨?_,rfl⟩
  simp [walkFile,across,List.map_map,Function.comp_def,bald_resolve_walk.sym]

#print axioms groups
#print axioms flags
#print axioms symbols
end LinkReference.Equivalence.DriverBindTables
