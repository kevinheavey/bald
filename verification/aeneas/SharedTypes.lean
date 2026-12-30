module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.style.nameCheck false

/-! Rust types that several catalog entries translate. An entry with `shared = true` takes them from here, so the types are the
same in all of them, and functions with the same translation are equal by `rfl`. `scripts/check-crates-aeneas.py` compares each
declaration with the one that Aeneas writes for the entry. The types in `Foreign` stay arbitrary, in every such entry. -/

namespace SharedTypes

class Foreign (model : outParam Type) where
  ShortBytes : Type
  Overrides : Type
  SectionSizes : Type
  SymbolFeatures : Type
  LazyRelocations : Type
  LinkStorage : Type
  SectionClass : Type
  NameFlags : Type
  SectionFeatures : Type
  getShortBytes : ShortBytes → Result (Slice Std.U8)

/-- Empty types, for the cases of an entry: an instance can start with `{ SharedTypes.units Unit with`. -/
@[reducible] def units (model : Type) : Foreign model where
  ShortBytes := Unit
  Overrides := Unit
  SectionSizes := Unit
  SymbolFeatures := Unit
  LazyRelocations := Unit
  LinkStorage := Unit
  SectionClass := Unit
  NameFlags := Unit
  SectionFeatures := Unit
  getShortBytes := fun _ => fail .panic

variable {σ : Type} [Foreign σ]


@[reducible, rust_type "bald_address_domains::Lma"]
def bald_address_domains.Lma := Std.U64

@[reducible, rust_type "bald_address_domains::FileOffset"]
def bald_address_domains.FileOffset := Std.U64

@[discriminant isize, rust_type "bald_elf_abi::layout::ElfClass"]
inductive bald_elf_abi.layout.ElfClass where
| Elf32 : bald_elf_abi.layout.ElfClass
| Elf64 : bald_elf_abi.layout.ElfClass

@[rust_type "bald_elf_abi::Dyn"]
structure bald_elf_abi.Dyn where
  d_tag : Std.I64
  d_val : Std.U64

@[rust_type "bald_elf_abi::Phdr"]
structure bald_elf_abi.Phdr where
  p_type : Std.U32
  p_flags : Std.U32
  p_offset : Std.U64
  p_vaddr : Std.U64
  p_paddr : Std.U64
  p_filesz : Std.U64
  p_memsz : Std.U64
  p_align : Std.U64

@[rust_type "bald_elf_abi::Rela"]
structure bald_elf_abi.Rela where
  r_offset : Std.U64
  r_info : Std.U64
  r_addend : Std.I64

@[rust_type "bald_elf_abi::Sym"]
structure bald_elf_abi.Sym where
  st_name : Std.U32
  st_info : Std.U8
  st_other : Std.U8
  st_shndx : Std.U16
  st_value : Std.U64
  st_size : Std.U64

@[rust_type "bald_elf_abi::Shdr"]
structure bald_elf_abi.Shdr where
  sh_name : Std.U32
  sh_type : Std.U32
  sh_flags : Std.U64
  sh_addr : Std.U64
  sh_offset : Std.U64
  sh_size : Std.U64
  sh_link : Std.U32
  sh_info : Std.U32
  sh_addralign : Std.U64
  sh_entsize : Std.U64

@[rust_type "bald_elf_abi::Ehdr"]
structure bald_elf_abi.Ehdr where
  e_ident : Array Std.U8 16#usize
  e_type : Std.U16
  e_machine : Std.U16
  e_version : Std.U32
  e_entry : Std.U64
  e_phoff : Std.U64
  e_shoff : Std.U64
  e_flags : Std.U32
  e_ehsize : Std.U16
  e_phentsize : Std.U16
  e_phnum : Std.U16
  e_shentsize : Std.U16
  e_shnum : Std.U16
  e_shstrndx : Std.U16

@[rust_type "bald_elf_abi::layout::Layout"]
structure bald_elf_abi.layout.Layout where
  word : Std.Usize
  ehdr_size : Std.Usize
  e_entry : Std.Usize
  e_phoff : Std.Usize
  e_shoff : Std.Usize
  e_flags : Std.Usize
  e_ehsize : Std.Usize
  e_phentsize : Std.Usize
  e_phnum : Std.Usize
  e_shentsize : Std.Usize
  e_shnum : Std.Usize
  e_shstrndx : Std.Usize
  phdr_size : Std.Usize
  p_offset : Std.Usize
  p_vaddr : Std.Usize
  p_filesz : Std.Usize
  p_memsz : Std.Usize
  shdr_size : Std.Usize
  sh_flags : Std.Usize
  sh_addr : Std.Usize
  sh_offset : Std.Usize
  sh_size : Std.Usize
  sh_link : Std.Usize
  sh_info : Std.Usize
  sh_addralign : Std.Usize
  sh_entsize : Std.Usize
  sym_size : Std.Usize
  st_value : Std.Usize
  st_size : Std.Usize
  st_info : Std.Usize
  st_other : Std.Usize
  st_shndx : Std.Usize
  dyn_size : Std.Usize
  rel_size : Std.Usize
  rela_size : Std.Usize

@[rust_type "bald_elf_abi::Dyn32"]
structure bald_elf_abi.Dyn32 where
  d_tag : Std.I32
  d_val : Std.U32

@[rust_type "bald_elf_abi::Rela32"]
structure bald_elf_abi.Rela32 where
  r_offset : Std.U32
  r_info : Std.U32
  r_addend : Std.I32

@[rust_type "bald_elf_abi::Rel32"]
structure bald_elf_abi.Rel32 where
  r_offset : Std.U32
  r_info : Std.U32

@[rust_type "bald_elf_abi::Sym32"]
structure bald_elf_abi.Sym32 where
  st_name : Std.U32
  st_value : Std.U32
  st_size : Std.U32
  st_info : Std.U8
  st_other : Std.U8
  st_shndx : Std.U16

@[rust_type "bald_elf_abi::Phdr32"]
structure bald_elf_abi.Phdr32 where
  p_type : Std.U32
  p_offset : Std.U32
  p_vaddr : Std.U32
  p_paddr : Std.U32
  p_filesz : Std.U32
  p_memsz : Std.U32
  p_flags : Std.U32
  p_align : Std.U32

@[rust_type "bald_elf_abi::Shdr32"]
structure bald_elf_abi.Shdr32 where
  sh_name : Std.U32
  sh_type : Std.U32
  sh_flags : Std.U32
  sh_addr : Std.U32
  sh_offset : Std.U32
  sh_size : Std.U32
  sh_link : Std.U32
  sh_info : Std.U32
  sh_addralign : Std.U32
  sh_entsize : Std.U32

@[rust_type "bald_elf_abi::Ehdr32"]
structure bald_elf_abi.Ehdr32 where
  e_ident : Array Std.U8 16#usize
  e_type : Std.U16
  e_machine : Std.U16
  e_version : Std.U32
  e_entry : Std.U32
  e_phoff : Std.U32
  e_shoff : Std.U32
  e_flags : Std.U32
  e_ehsize : Std.U16
  e_phentsize : Std.U16
  e_phnum : Std.U16
  e_shentsize : Std.U16
  e_shnum : Std.U16
  e_shstrndx : Std.U16

@[rust_type "bald_global_name::ShortBytes"]
abbrev bald_global_name.ShortBytes := Foreign.ShortBytes

@[rust_fun "bald_global_name::{bald_global_name::ShortBytes<'link>}::get"]
def bald_global_name.ShortBytes.get : bald_global_name.ShortBytes → Result (Slice Std.U8) :=
  Foreign.getShortBytes

@[rust_type "bald_input_decompress::sections::Overrides"]
abbrev bald_input_decompress.sections.Overrides := Foreign.Overrides

@[rust_type "bald_input_facts::member::GsymMeta"]
structure bald_input_facts.member.GsymMeta where
  len : Std.U32
  flags : Std.U32
  h : Std.U64
  c : Std.U64

@[rust_type "bald_input_facts::section_sizes::SectionSizes"]
abbrev bald_input_facts.section_sizes.SectionSizes := Foreign.SectionSizes

@[rust_type "bald_input_facts::symbol_features::SymbolFeatures"]
abbrev bald_input_facts.symbol_features.SymbolFeatures := Foreign.SymbolFeatures

@[rust_type "bald_input_origin::Origin"]
structure bald_input_origin.Origin where
  archive_name_len : Std.U32
  rank : Std.U32
  extraction_order : Std.U32

@[rust_type "bald_input_relocations::lazy::LazyRelocations"]
abbrev bald_input_relocations.lazy.LazyRelocations := Foreign.LazyRelocations

@[rust_type "bald_reloc_records::CompactRela"]
structure bald_reloc_records.CompactRela where
  offset : Std.U32
  addend : Std.I32
  info : Std.U32

@[discriminant isize, rust_type "bald_reloc_records::Relocations"]
inductive bald_reloc_records.Relocations where
| Full : Slice bald_elf_abi.Rela → bald_reloc_records.Relocations
| Compact :
  Slice bald_reloc_records.CompactRela →
  bald_reloc_records.Relocations

@[rust_type "bald_input_relocations::RelaTables"]
structure bald_input_relocations.RelaTables where
  slots : Slice Std.U32
  tables : Slice bald_reloc_records.Relocations
  deferred : Bool

@[rust_type "bald_input_storage::LinkStorage"]
abbrev bald_input_storage.LinkStorage := Foreign.LinkStorage

@[reducible, rust_type "bald_input_types::FileId"]
def bald_input_types.FileId := Std.U32

@[reducible, rust_type "bald_input_types::SectionId"]
def bald_input_types.SectionId := Std.U32

@[reducible, rust_type "bald_input_types::ComdatGroupId"]
def bald_input_types.ComdatGroupId := Std.U32

@[reducible, rust_type "bald_input_types::SymbolId"]
def bald_input_types.SymbolId := Std.U32

@[reducible, rust_type "bald_input_types::GlobalId"]
def bald_input_types.GlobalId := Std.U32

@[reducible, rust_type "bald_input_types::SymbolValue"]
def bald_input_types.SymbolValue := Std.U64

@[rust_type "bald_input_types::InputSymbolId"]
structure bald_input_types.InputSymbolId where
  file : bald_input_types.FileId
  sym : bald_input_types.SymbolId

@[rust_type "bald_input_types::ComdatGroup"]
structure bald_input_types.ComdatGroup where
  confirm : Std.U64
  members : Slice bald_input_types.SectionId
  sig_len : Std.U32
  shard : Std.U8
  comdat : Bool

@[reducible, rust_type "bald_input_types::SectionNameLength"]
def bald_input_types.SectionNameLength := Std.U32

@[reducible, rust_type "bald_input_types::CacheRecordId"]
def bald_input_types.CacheRecordId :=
  core.num.nonzero.NonZero Std.U32 core.num.niche_types.NonZeroU32Inner

@[rust_type "bald_section_class::SectionClass"]
abbrev bald_section_class.SectionClass := Foreign.SectionClass

@[rust_type "bald_section_class::features::NameFlags"]
abbrev bald_section_class.features.NameFlags := Foreign.NameFlags

@[rust_type "bald_section_class::features::SectionFeatures"]
abbrev bald_section_class.features.SectionFeatures := Foreign.SectionFeatures

@[rust_type "bald_input_types::ObjectFile"]
structure bald_input_types.ObjectFile where
  «name» : Str
  cache_record : Option bald_input_types.CacheRecordId
  data : Slice Std.U8
  e_machine : Std.U16
  elf32 : Bool
  big_endian : Bool
  e_flags : Std.U32
  origin : bald_input_origin.Origin
  name_flags : bald_section_class.features.NameFlags
  section_features : bald_section_class.features.SectionFeatures
  common_storage : Option (core.num.nonzero.NonZero Std.U32
    core.num.niche_types.NonZeroU32Inner)
  has_deplibs : Bool
  attributes_section : Option (core.num.nonzero.NonZero Std.U32
    core.num.niche_types.NonZeroU32Inner)
  sections : Slice bald_elf_abi.Shdr
  shstrtab : Slice Std.U8
  symbols : Slice bald_elf_abi.Sym
  strtab : Slice Std.U8
  shndx_ext : Slice Std.U32
  first_global : Std.Usize
  relas : bald_input_relocations.RelaTables
  lazy_relas : Slice bald_input_relocations.lazy.LazyRelocations
  storage : bald_input_storage.LinkStorage
  alloc_rela_count : Std.Usize
  comdat_groups : Slice bald_input_types.ComdatGroup
  comdat_order : Slice bald_input_types.ComdatGroupId
  comdat_offsets : Array Std.U32 17#usize
  comdat_bytes : Slice Std.U32
  gsym_meta : Slice bald_input_facts.member.GsymMeta
  sec_name_lens : Slice bald_input_types.SectionNameLength
  sec_class : Slice bald_section_class.SectionClass
  copied_bytes : Std.U64
  section_sizes : bald_input_facts.section_sizes.SectionSizes
  merge_bytes : Std.U64
  versioned_globals : Bool
  symbol_features : bald_input_facts.symbol_features.SymbolFeatures
  has_merge_symbol : Bool
  may_have_link_order : Bool
  unknown_alloc_type : Bool
  nonalloc_relocations : Bool
  link_order_sections : Slice Std.U32
  version_codes : Slice Std.U32
  place_hints : Slice Std.U32
  decompressed : Option bald_input_decompress.sections.Overrides

@[reducible, rust_type "bald_layout_merge_types::MergeMapId"]
def bald_layout_merge_types.MergeMapId := Std.U32

@[reducible, rust_type "bald_layout_merge_types::OutputSectionId"]
def bald_layout_merge_types.OutputSectionId := Std.U32

@[reducible, rust_type "bald_layout_merge_types::SectionOrigin"]
def bald_layout_merge_types.SectionOrigin :=
  core.num.nonzero.NonZero Std.U32 core.num.niche_types.NonZeroU32Inner

@[reducible, rust_type "bald_output_section_bits::ScriptInputPolicy"]
def bald_output_section_bits.ScriptInputPolicy := Std.U8

@[reducible, rust_type "bald_output_section_bits::BackendMetadata"]
def bald_output_section_bits.BackendMetadata := Std.U8

@[reducible, rust_type "bald_output_section_bits::HostedInputs"]
def bald_output_section_bits.HostedInputs := Std.U8

@[rust_type "bald_layout_merge_types::OutputSection"]
structure bald_layout_merge_types.OutputSection where
  «name» : Slice Std.U8
  flags : Std.U64
  sh_type : Std.U32
  script_command : Option bald_layout_merge_types.SectionOrigin
  align : Std.U64
  size : Std.U64
  entsize : Std.U64
  addr : Std.U64
  lma : bald_address_domains.Lma
  offset : bald_address_domains.FileOffset
  rank : Std.U16
  mbind_node : Std.U16
  inputs : bald_output_section_bits.HostedInputs
  script_name_primary : Bool
  backend_metadata : bald_output_section_bits.BackendMetadata
  script_input_policy : bald_output_section_bits.ScriptInputPolicy

@[rust_type "bald_layout_merge_types::MergeFrag"]
structure bald_layout_merge_types.MergeFrag where
  in_off : Std.U32
  out_off : Std.U32
  len : Std.U32
  owned : Bool
  shard : Std.U8

@[reducible, rust_type "bald_layout_placement::PlacementTarget"]
def bald_layout_placement.PlacementTarget := Std.U32

@[rust_type "bald_layout_placement::Placement"]
structure bald_layout_placement.Placement where
  out_sec : bald_layout_placement.PlacementTarget
  offset : Std.U64

@[rust_type "bald_layout_placement::Segment"]
structure bald_layout_placement.Segment where
  flags : Std.U32
  first : Std.Usize
  last : Std.Usize
  vaddr : Std.U64
  paddr : Std.U64
  offset : Std.U64
  filesz : Std.U64
  memsz : Std.U64
  align : Std.U64

@[reducible, rust_type "bald_resolve_types::DynamicSource"]
def bald_resolve_types.DynamicSource := Std.U32

@[discriminant isize, rust_type "bald_resolve_types::Definition"]
inductive bald_resolve_types.Definition where
| Section : bald_input_types.InputSymbolId → bald_resolve_types.Definition
| Common : Std.U64 → Std.U64 → bald_resolve_types.Definition
| LinkerDefined : bald_resolve_types.Definition
| Absolute :
  Std.U64 →
  Std.U64 →
  Std.U8 →
  Bool →
  bald_resolve_types.Definition
| WeakUndef : bald_resolve_types.Definition
| DeferredUndef : bald_resolve_types.Definition
| Dynamic :
  bald_resolve_types.DynamicSource →
  Std.U8 →
  Std.U64 →
  Bool →
  bald_resolve_types.Definition
| DiscardedCommon : Std.U64 → bald_resolve_types.Definition

@[discriminant isize, rust_type "bald_resolve_types::LostCopy"]
inductive bald_resolve_types.LostCopy where
| None : bald_resolve_types.LostCopy
| Strong : bald_resolve_types.LostCopy
| Unique : bald_resolve_types.LostCopy
| Weak : bald_resolve_types.LostCopy

@[reducible, rust_type "bald_resolve_types::UniqueState"]
def bald_resolve_types.UniqueState := Std.U8

@[rust_type "bald_resolve_types::Global"]
structure bald_resolve_types.Global where
  «name» : bald_global_name.ShortBytes
  strong : Std.U32
  «def» : bald_resolve_types.Definition
  rank : Std.U8
  undef_type : Std.U8
  visibility : Std.U8
  tls : Std.U8
  lost_copy : bald_resolve_types.LostCopy
  version_alias : Bool
  variant_cc : Bool
  unique : bald_resolve_types.UniqueState

@[reducible, rust_type "bald_resolve_types::GlobalValues"]
def bald_resolve_types.GlobalValues :=
  alloc.vec.Vec bald_input_types.SymbolValue

@[discriminant isize, rust_type "bald_pe_output_field::Failure"]
inductive bald_pe_output_field.Failure where
| Outside : Std.Usize → bald_pe_output_field.Failure
| Overflow : Std.I128 → bald_pe_output_field.Failure
| Misaligned : Std.I64 → bald_pe_output_field.Failure
| NoSection : bald_pe_output_field.Failure
| SectionOffset : Std.U64 → bald_pe_output_field.Failure
| NotMovable : bald_pe_output_field.Failure
| Unsupported : bald_pe_output_field.Failure

@[reducible, rust_type "bald_coff_types::SymbolId"]
def bald_coff_types.SymbolId := Std.U32

@[rust_type "bald_coff_types::Reloc"]
structure bald_coff_types.Reloc where
  virtual_address : Std.U32
  symbol : bald_coff_types.SymbolId
  rtype : Std.U16

@[rust_type "bald_macho_chain_encoding::Auth"]
structure bald_macho_chain_encoding.Auth where
  key : Std.U8
  diversity : Std.U16
  addr_div : Bool

@[reducible, rust_type "bald_macho_ids::DylibOrdinal"]
def bald_macho_ids.DylibOrdinal := Std.I64

@[reducible, rust_type "bald_macho_ids::OutputSegmentId"]
def bald_macho_ids.OutputSegmentId := Std.U8

@[rust_type "bald_macho_opcodes::Rebase"]
structure bald_macho_opcodes.Rebase where
  seg : bald_macho_ids.OutputSegmentId
  seg_off : Std.U64
  auth : Option bald_macho_chain_encoding.Auth

@[rust_type "bald_macho_opcodes::Bind"]
structure bald_macho_opcodes.Bind where
  seg : bald_macho_ids.OutputSegmentId
  seg_off : Std.U64
  dylib_ordinal : bald_macho_ids.DylibOrdinal
  «name» : alloc.vec.Vec Std.U8
  addend : Std.I64
  weak : Bool
  auth : Option bald_macho_chain_encoding.Auth

@[rust_type "bald_macho_opcodes::WeakBind"]
structure bald_macho_opcodes.WeakBind where
  seg : bald_macho_ids.OutputSegmentId
  seg_off : Std.U64
  «name» : alloc.vec.Vec Std.U8
  addend : Std.I64
  auth : Option bald_macho_chain_encoding.Auth

@[discriminant isize, rust_type "bald_macho_opcodes::Unencodable"]
inductive bald_macho_opcodes.Unencodable where
| Segment : Std.U8 → bald_macho_opcodes.Unencodable
| Library : Std.I64 → bald_macho_opcodes.Unencodable

@[discriminant isize, rust_type "bald_macho_chain_encoding::Unfit"]
inductive bald_macho_chain_encoding.Unfit where
| Offset : Std.U64 → Std.U32 → bald_macho_chain_encoding.Unfit
| Authenticated : Std.U64 → bald_macho_chain_encoding.Unfit

@[discriminant isize, rust_type "bald_macho_chain_encoding::error::ChainError"]
inductive bald_macho_chain_encoding.error.ChainError where
| Pages : Std.U64 → bald_macho_chain_encoding.error.ChainError
| Start : Std.U64 → bald_macho_chain_encoding.error.ChainError
| Stride :
  Std.U64 →
  Std.U64 →
  Std.U64 →
  bald_macho_chain_encoding.error.ChainError
| Straddles : Std.U64 → bald_macho_chain_encoding.error.ChainError
| Far : Std.U64 → Std.U64 → bald_macho_chain_encoding.error.ChainError
| Record : bald_macho_chain_encoding.error.ChainError
| Outside : Std.U64 → bald_macho_chain_encoding.error.ChainError
| Target :
  bald_macho_chain_encoding.Unfit →
  bald_macho_chain_encoding.error.ChainError

@[discriminant isize, rust_type "bald_macho_chain_encoding::error::PlanError"]
inductive bald_macho_chain_encoding.error.PlanError where
| End : Std.U64 → Std.U64 → bald_macho_chain_encoding.error.PlanError
| Owners : Std.U64 → bald_macho_chain_encoding.error.PlanError
| Import :
  Std.Usize →
  Std.Usize →
  bald_macho_chain_encoding.error.PlanError
| Records : bald_macho_chain_encoding.error.PlanError
| Before : Std.U64 → bald_macho_chain_encoding.error.PlanError
| Left : Std.Usize → Std.Usize → bald_macho_chain_encoding.error.PlanError
| Names : bald_macho_chain_encoding.error.PlanError
| Ordinal : Std.I64 → bald_macho_chain_encoding.error.PlanError
| Chain :
  bald_macho_chain_encoding.error.ChainError →
  bald_macho_chain_encoding.error.PlanError

@[discriminant u32 [1,2,3], rust_type
  "bald_macho_chain_encoding::imports::ImportFormat"]
inductive bald_macho_chain_encoding.imports.ImportFormat where
| Plain : bald_macho_chain_encoding.imports.ImportFormat
| Addend : bald_macho_chain_encoding.imports.ImportFormat
| Wide : bald_macho_chain_encoding.imports.ImportFormat

@[rust_type "bald_macho_chain_encoding::imports::ImportRow"]
structure bald_macho_chain_encoding.imports.ImportRow where
  ordinal : Std.I64
  weak : Bool
  name_offset : Std.U32
  addend : Std.I64

@[reducible, rust_type "bald_macho_chain_encoding::ImportId"]
def bald_macho_chain_encoding.ImportId := Std.U32

@[discriminant isize, rust_type "bald_macho_chain_encoding::FixupKind"]
inductive bald_macho_chain_encoding.FixupKind where
| Rebase : Std.U64 → bald_macho_chain_encoding.FixupKind
| Bind :
  bald_macho_chain_encoding.ImportId →
  Std.I64 →
  bald_macho_chain_encoding.FixupKind

@[rust_type "bald_macho_chain_encoding::Fixup"]
structure bald_macho_chain_encoding.Fixup where
  offset : Std.U64
  kind : bald_macho_chain_encoding.FixupKind
  auth : Option bald_macho_chain_encoding.Auth

@[reducible, rust_type "bald_macho_chain_encoding::ImportRecordId"]
def bald_macho_chain_encoding.ImportRecordId := Std.U32

@[discriminant isize, rust_type "bald_macho_chain_encoding::PreparedFixupKind"]
inductive bald_macho_chain_encoding.PreparedFixupKind where
| Rebase : Std.U64 → bald_macho_chain_encoding.PreparedFixupKind
| Bind :
  bald_macho_chain_encoding.ImportRecordId →
  Std.I64 →
  bald_macho_chain_encoding.PreparedFixupKind

@[reducible, rust_type "bald_macho_chain_encoding::RuntimeOffset"]
def bald_macho_chain_encoding.RuntimeOffset := Std.U64

@[reducible, rust_type "bald_macho_chain_encoding::FileOffset"]
def bald_macho_chain_encoding.FileOffset := Std.U64

@[rust_type "bald_macho_chain_encoding::SegmentSpan"]
structure bald_macho_chain_encoding.SegmentSpan where
  offset : bald_macho_chain_encoding.RuntimeOffset
  size : Std.U64
  file_offset : bald_macho_chain_encoding.FileOffset

@[rust_type "bald_macho_chain_encoding::Import"]
structure bald_macho_chain_encoding.Import where
  «name» : alloc.vec.Vec Std.U8
  lib_ordinal : bald_macho_ids.DylibOrdinal
  weak : Bool

@[rust_type "bald_macho_chain_encoding::Encoding"]
structure bald_macho_chain_encoding.Encoding where
  absolute : Bool
  page_size : Std.U64
  arm64e : Bool
  base : Std.U64

@[rust_type "bald_macho_chain_encoding::Numbered"]
structure bald_macho_chain_encoding.Numbered where
  rows : alloc.vec.Vec (bald_macho_chain_encoding.ImportId × Std.I64)
  records : alloc.vec.Vec (Option bald_macho_chain_encoding.ImportRecordId)

@[rust_type "bald_macho_types::RelocationInfo"]
structure bald_macho_types.RelocationInfo where
  r_address : Std.I32
  r_info : Std.U32

@[discriminant isize, rust_type "bald_macho_read::pairs::Pairing"]
inductive bald_macho_read.pairs.Pairing where
| Single : bald_macho_read.pairs.Pairing
| Subtrahend :
  Option bald_macho_types.RelocationInfo →
  bald_macho_read.pairs.Pairing
| Minuend : bald_macho_read.pairs.Pairing

@[rust_type "bald_macho_read::pairs::ExplicitAddend"]
structure bald_macho_read.pairs.ExplicitAddend where
  index : Std.Usize
  value : Std.I64

@[rust_type "bald_macho_read::pairs::PairedRelocation"]
structure bald_macho_read.pairs.PairedRelocation where
  index : Std.Usize
  reloc : bald_macho_types.RelocationInfo
  explicit_addend : Option bald_macho_read.pairs.ExplicitAddend
  pairing : bald_macho_read.pairs.Pairing

@[discriminant isize, rust_type "bald_macho_read::pairs::Dialect"]
inductive bald_macho_read.pairs.Dialect where
| Arm64 : bald_macho_read.pairs.Dialect
| Arm : bald_macho_read.pairs.Dialect
| X86_64 : bald_macho_read.pairs.Dialect
| Other : bald_macho_read.pairs.Dialect

@[rust_type "bald_macho_read::pairs::PairedRelocations"]
structure bald_macho_read.pairs.PairedRelocations where
  relocs : Slice bald_macho_types.RelocationInfo
  next : Std.Usize
  dialect : bald_macho_read.pairs.Dialect
  after_subtractor : Bool

end SharedTypes
