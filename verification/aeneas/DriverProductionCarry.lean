import DriverProductionCarryLookup
import ObjectNames

/-! The same Rust ObjectFile has separate Lean types under the parser
and output roots. Only the representations hidden by one of the catalogs
are parameters. Neither the file tables nor the side rows are inputs. -/
open Aeneas Aeneas.Std Result LinkBytes
namespace bald_input_parse.DriverProductionCarry
open Relr.Elf.Objects (readInfoAs)

structure Views (σ τ : Type) [Foreign σ] [bald_output_apply_types.Foreign τ] where
  cache : bald_input_types.CacheRecordId (σ := σ) → bald_output_apply_types.bald_input_types.CacheRecordId
  names : bald_section_class.features.NameFlags → SharedTypes.Foreign.NameFlags (model := τ)
  features : bald_section_class.features.SectionFeatures → SharedTypes.Foreign.SectionFeatures (model := τ)
  deferred : bald_input_relocations.lazy.LazyRelocations (σ := σ) → SharedTypes.Foreign.LazyRelocations (model := τ)
  storage : bald_input_storage.LinkStorage (σ := σ) → SharedTypes.Foreign.LinkStorage (model := τ)
  classOf : bald_section_class.SectionClass → SharedTypes.Foreign.SectionClass (model := τ)
  sizes : bald_input_facts.section_sizes.SectionSizes → SharedTypes.Foreign.SectionSizes (model := τ)
  symbols : bald_input_facts.symbol_features.SymbolFeatures → SharedTypes.Foreign.SymbolFeatures (model := τ)
  edits : bald_input_decompress.sections.Overrides → SharedTypes.Foreign.Overrides (model := τ)

/-- An output world that keeps every parser representation hidden by
SharedTypes. Cache IDs alone are abstract in the other direction. -/
inductive Kept (σ : Type) where
  | mk

instance keptForeign (σ : Type) [Foreign σ] : SharedTypes.Foreign (Kept σ) where
  ShortBytes := Slice Std.U8
  getShortBytes := ok
  Overrides := bald_input_decompress.sections.Overrides
  SectionSizes := bald_input_facts.section_sizes.SectionSizes
  SymbolFeatures := bald_input_facts.symbol_features.SymbolFeatures
  LazyRelocations := bald_input_relocations.lazy.LazyRelocations (σ := σ)
  LinkStorage := bald_input_storage.LinkStorage (σ := σ)
  SectionClass := bald_section_class.SectionClass
  NameFlags := bald_section_class.features.NameFlags
  SectionFeatures := bald_section_class.features.SectionFeatures

def keep {σ : Type} [Foreign σ]
    (cache : bald_input_types.CacheRecordId (σ := σ) → bald_output_apply_types.bald_input_types.CacheRecordId) :
    Views σ (Kept σ) := ⟨cache,id,id,id,id,id,id,id,id⟩

variable {σ τ : Type} [Foreign σ] [bald_output_apply_types.Foreign τ]

def file (v : Views σ τ) (a : bald_input_types.ObjectFile (σ := σ)) :
    bald_output_apply_types.bald_input_types.ObjectFile (σ := τ) where
  «name» := a.name
  cache_record := a.cache_record.map v.cache
  data := a.data
  e_machine := a.e_machine
  elf32 := a.elf32
  big_endian := a.big_endian
  e_flags := a.e_flags
  origin := ⟨a.origin.archive_name_len,a.origin.rank,a.origin.extraction_order⟩
  name_flags := v.names a.name_flags
  section_features := v.features a.section_features
  common_storage := a.common_storage
  has_deplibs := a.has_deplibs
  attributes_section := a.attributes_section
  sections := across shdr a.sections
  shstrtab := a.shstrtab
  symbols := across sym a.symbols
  strtab := a.strtab
  shndx_ext := a.shndx_ext
  first_global := a.first_global
  local_frames := a.local_frames.map fun r =>
    ⟨r.bounds,r.cie,r.kind,r.rows,across shdr r.headers,r.section,r.data,across sym r.symbols,r.first_global,tables r.relas⟩
  relas := tables a.relas
  lazy_relas := across v.deferred a.lazy_relas
  storage := v.storage a.storage
  alloc_rela_count := a.alloc_rela_count
  comdat_groups := across groupRow a.comdat_groups
  comdat_order := a.comdat_order
  comdat_offsets := a.comdat_offsets
  comdat_bytes := a.comdat_bytes
  gsym_meta := across nameRow a.gsym_meta
  sec_name_lens := a.sec_name_lens
  sec_class := across v.classOf a.sec_class
  copied_bytes := a.copied_bytes
  section_sizes := v.sizes a.section_sizes
  merge_bytes := a.merge_bytes
  versioned_globals := a.versioned_globals
  symbol_features := v.symbols a.symbol_features
  has_merge_symbol := a.has_merge_symbol
  may_have_link_order := a.may_have_link_order
  unknown_alloc_type := a.unknown_alloc_type
  nonalloc_relocations := a.nonalloc_relocations
  link_order_sections := a.link_order_sections
  version_codes := a.version_codes
  place_hints := a.place_hints
  decompressed := a.decompressed.map v.edits

/-- The object projection for the parse stage of BaldStage.Inner.types. -/
def materialize (v : Views σ τ) (a : bald_input_types.ObjectFile (σ := σ)) : BaldStage.Parsed τ :=
  ⟨file v a,rows a.relas⟩

theorem carried (v : Views σ τ) (a : bald_input_types.ObjectFile (σ := σ)) :
    Carried a (materialize v a).file := by
  constructor <;> simp [materialize,file,across]

theorem metadata (v : Views σ τ) (a : bald_input_types.ObjectFile (σ := σ)) :
    (materialize v a).file.gsym_meta.val = a.gsym_meta.val.map nameRow ∧
    (materialize v a).file.comdat_groups.val = a.comdat_groups.val.map groupRow ∧
    (materialize v a).file.comdat_order = a.comdat_order ∧
    (materialize v a).file.comdat_offsets = a.comdat_offsets := by
  simp [materialize,file,across]

variable [Calls σ]

/-- A positive slot of the materialized file leads to the same table that
the parser returns. The get result includes absence past the last row. -/
theorem stored_rows (v : Views σ τ) (layouts : Layouts σ)
    {par storage options} {nm : Str} {d : Slice Std.U8} {a f}
    (gnu : options.lld = false)
    (validation : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a)))
    (read : readInfoAs 8 1 (bytes d.val) = .ok f)
    {i : Std.Usize} {x slot} (here : a.sections.val[i.val]? = some x) (loaded : Loaded x)
    (at_ : (materialize v a).file.relas.slots.val[i.val]? = some slot) (pos : slot.val ≠ 0) :
    ∃ r, bald_input_types.ObjectFile.relas_for (σ := σ) a i = ok (.Ok r) ∧
      (materialize v a).file.relas.tables.val[slot.val-1]? = some (table r) ∧
      ∀ k : Std.Usize, bald_output_apply_types.bald_reloc_records.Relocations.get (table r) k =
        ok ((materialize v a).rows i.val)[k.val]? := by
  obtain ⟨r,call,found,_,each⟩ := loaded_rows layouts gnu validation run read here loaded
  exact ⟨r,call,stored found at_ pos,each⟩

/-- The parser and reference succeeded on the same GNU x86-64 input.
The marker and cast conditions are those of ReaderFile. -/
theorem reads (v : Views σ τ) (layouts : Layouts σ)
    (relas : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf)
    {par storage options} {nm : Str} {d : Slice Std.U8} {a f}
    (gnu : options.lld = false)
    (validation : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (unmarked : Relr.Elf.bytes (bytes d.val) 14 ≠ 2 ∧ Relr.Elf.bytes (bytes d.val) 15 ≠ 1)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a)))
    (read : readInfoAs 8 1 (bytes d.val) = .ok f) :
    BaldStage.Reads (materialize v a) (bytes d.val) f :=
  object_file_relocations layouts relas gnu validation unmarked run (carried v a)
    (beside layouts gnu validation run read) read

#print axioms carried
#print axioms metadata
#print axioms stored_rows
#print axioms reads
end bald_input_parse.DriverProductionCarry
