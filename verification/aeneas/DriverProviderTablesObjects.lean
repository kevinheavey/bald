import DriverProviderPair

/-! The flag producer sees the very same objects as the scanner.
Instantiate opaque Rust types by their concrete scan-side carriers. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverProviderTables
open DriverProviderPair
open bald_input_parse.DriverProductionCarry (Kept across)
attribute [local instance] scanEnv
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {σ : Type} [bald_input_parse.Foreign σ] [ScanTypes σ]

@[reducible] def producer (σ : Type) [bald_input_parse.Foreign σ] [s : ScanTypes σ] :
    bald_reloc.Foreign (Kept σ) where
  type0 := s.parent
  type1 := SharedTypes.Foreign.Overrides (model := Kept σ)
  type2 := SharedTypes.Foreign.SectionSizes (model := Kept σ)
  type3 := SharedTypes.Foreign.SymbolFeatures (model := Kept σ)
  type4 := s.keys
  type5 := SharedTypes.bald_input_origin.Origin
  type6 := SharedTypes.Foreign.LazyRelocations (model := Kept σ)
  type7 := SharedTypes.bald_input_relocations.RelaTables
  type8 := SharedTypes.Foreign.LinkStorage (model := Kept σ)
  type9 := s.arena
  type10 := SharedTypes.Foreign.SectionClass (model := Kept σ)
  type11 := SharedTypes.Foreign.NameFlags (model := Kept σ)
  type12 := SharedTypes.Foreign.SectionFeatures (model := Kept σ)
  type13 := s.keyed
  type14 := s.shard

attribute [local instance] producer

def symbol (s : SharedTypes.bald_elf_abi.Sym) : bald_reloc.bald_elf_abi.Sym :=
  ⟨s.st_name,s.st_info,s.st_other,s.st_shndx,s.st_value,s.st_size⟩

def file (x : SharedTypes.bald_input_types.ObjectFile (σ := Kept σ)) :
    bald_reloc.bald_input_types.ObjectFile (σ := Kept σ) where
  «name» := x.«name»
  cache_record := x.cache_record
  data := x.data
  e_machine := x.e_machine
  elf32 := x.elf32
  big_endian := x.big_endian
  e_flags := x.e_flags
  origin := x.origin
  name_flags := x.name_flags
  section_features := x.section_features
  common_storage := x.common_storage
  has_deplibs := x.has_deplibs
  attributes_section := x.attributes_section
  sections := across (fun h => ⟨h.sh_name,h.sh_type,h.sh_flags,h.sh_addr,h.sh_offset,
    h.sh_size,h.sh_link,h.sh_info,h.sh_addralign,h.sh_entsize⟩) x.sections
  shstrtab := x.shstrtab
  symbols := across symbol x.symbols
  strtab := x.strtab
  shndx_ext := x.shndx_ext
  first_global := x.first_global
  local_frames := x.local_frames.map fun r =>
    ⟨r.bounds,r.cie,r.kind,r.rows,across (fun h => ⟨h.sh_name,h.sh_type,h.sh_flags,h.sh_addr,h.sh_offset,
    h.sh_size,h.sh_link,h.sh_info,h.sh_addralign,h.sh_entsize⟩) r.headers,r.section,r.data,
      across symbol r.symbols,r.first_global,r.relas⟩
  relas := x.relas
  lazy_relas := x.lazy_relas
  storage := x.storage
  alloc_rela_count := x.alloc_rela_count
  comdat_groups := across (fun g =>
    ⟨g.confirm,g.members,g.sig_len,g.shard,g.comdat⟩) x.comdat_groups
  comdat_order := x.comdat_order
  comdat_offsets := x.comdat_offsets
  comdat_bytes := x.comdat_bytes
  gsym_meta := across (fun m => ⟨m.len,m.flags,m.h,m.c⟩) x.gsym_meta
  sec_name_lens := x.sec_name_lens
  sec_class := x.sec_class
  copied_bytes := x.copied_bytes
  section_sizes := x.section_sizes
  merge_bytes := x.merge_bytes
  versioned_globals := x.versioned_globals
  symbol_features := x.symbol_features
  has_merge_symbol := x.has_merge_symbol
  may_have_link_order := x.may_have_link_order
  unknown_alloc_type := x.unknown_alloc_type
  nonalloc_relocations := x.nonalloc_relocations
  link_order_sections := x.link_order_sections
  version_codes := x.version_codes
  place_hints := x.place_hints
  decompressed := x.decompressed

abbrev Population (σ : Type) [bald_input_parse.Foreign σ] :=
  Slice (BaldStage.Parsed (Kept σ))

def objects (us : Population σ) := across (fun u => u.file) us
def files (us : Population σ) := across file (objects us)

theorem info (us : Population σ) :
    (files us).val.map (fun v => v.symbols.val.map (·.st_info)) =
      us.val.map (fun u => u.file.symbols.val.map (·.st_info)) := by
  simp [files,objects,across,file,List.map_map,Function.comp_def,symbol]

def vector {α β : Type} (f : α → β) (v : alloc.vec.Vec α) : alloc.vec.Vec β :=
  .from (v.val.map f) (by rw [List.length_map]; exact v.property)

#print axioms info
end LinkReference.Equivalence.DriverProviderTables
