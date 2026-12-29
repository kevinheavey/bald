import DriverProviderTablesObjects

/-! Transfer the complete scan resolution to the producer catalog.
In particular, file_globals is passed unchanged, including unused slots. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverProviderTables
open DriverProviderPair
open bald_input_parse.DriverProductionCarry (Kept across)
attribute [local instance] scanEnv
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {σ : Type} [bald_input_parse.Foreign σ] [ScanTypes σ]
attribute [local instance] producer
open DriverProductionFlags

def source : SharedTypes.bald_resolve_types.Definition → bald_reloc.bald_resolve_types.Definition
  | .Section o => .Section ⟨o.file,o.sym⟩
  | .Common a b => .Common a b
  | .LinkerDefined => .LinkerDefined
  | .Absolute a b c d => .Absolute a b c d
  | .WeakUndef => .WeakUndef
  | .DeferredUndef => .DeferredUndef
  | .Dynamic a b c d => .Dynamic a b c d
  | .DiscardedCommon n => .DiscardedCommon n

theorem roundtrip (d : SharedTypes.bald_resolve_types.Definition) :
    definition (source d) = d := by cases d <;> rfl

def global (g : SharedTypes.bald_resolve_types.Global (σ := Kept σ)) :
    bald_reloc.bald_resolve_types.Global :=
  ⟨g.name,g.strong,source g.def,g.rank,g.undef_type,g.visibility,g.tls,
    (match g.lost_copy with
      | .None => .None
      | .Unique => .Unique
      | .Weak => .Weak
      | .Strong => .Strong),g.version_alias,g.variant_cc,g.unique⟩

def values {K V W : Type} (f : V → W) (h : std.collections.hash.map.HashMap K V) :
    std.collections.hash.map.HashMap K W :=
  ⟨h.entries.map fun p => (p.1,f p.2)⟩

def script (s : bald_reloc_scan_x86_64.bald_resolve_types.ScriptSymbol) :
    bald_reloc.bald_resolve_types.ScriptSymbol :=
  ⟨s.thumb,s.global,s.sym_type,(match s.section with
    | .Evaluated => .Evaluated
    | .Absolute => .Absolute
    | .RelativeTo i => .RelativeTo i),s.alias⟩

def target : bald_reloc_scan_x86_64.bald_resolve_types.CrossRefTarget →
    bald_reloc.bald_resolve_types.CrossRefTarget
  | .Output i => .Output i
  | .Named n => .Named n

abbrev Resolution (σ : Type) [bald_input_parse.Foreign σ] [ScanTypes σ] :=
  bald_reloc_scan_x86_64.bald_resolve_types.Resolution (σ := Kept σ)

def resolution (x : Resolution σ) : bald_reloc.bald_resolve_types.Resolution (σ := Kept σ) where
  lld_symbol_ranks := x.lld_symbol_ranks
  lazy_definitions := x.lazy_definitions
  lazy_default_versions := x.lazy_default_versions
  name_hash_keys := x.name_hash_keys
  globals := vector global x.globals
  values := x.values
  file_globals := x.file_globals
  shards := ⟨x.shards.maps,x.shards.keyed⟩
  start_stop_defined := x.start_stop_defined
  start_stop_renamed := x.start_stop_renamed
  linker_aliases := x.linker_aliases
  defsym_aliases := x.defsym_aliases
  has_common := x.has_common
  mixed_tls := x.mixed_tls
  undefined := x.undefined
  undefined_tail := x.undefined_tail
  positional_history := vector (fun
    | .Demand i f => .Demand i f
    | .WeakDefinition i f => .WeakDefinition i f
    | .CommonDefinition i k => .CommonDefinition i k) x.positional_history
  strong_dynamic_references := x.strong_dynamic_references
  absolute_assigned := x.absolute_assigned
  fixed_assigned := x.fixed_assigned
  moving_absolute_assigned := x.moving_absolute_assigned
  script_symbols := vector script x.script_symbols
  dso_name_globals := x.dso_name_globals
  rejected_symbols := vector (values fun r =>
    ⟨r.original.map source,r.hidden,r.original_rank,r.original_visibility⟩) x.rejected_symbols
  active_script_provides := match x.active_script_provides with
    | .Resolved => .Resolved
    | .Inactive => .Inactive
    | .Overrides h => .Overrides h
  script_locals := x.script_locals
  inherited_version_nodes := x.inherited_version_nodes.map fun h =>
    ⟨h.base_globals,vector (fun n => ⟨n.global,source n.definition,n.rank,n.value,
      n.script_symbol.map script⟩) h.originals,h.nodes⟩
  original_script_defs := values source x.original_script_defs
  discarded_dynamic_sizes := x.discarded_dynamic_sizes
  excluded_visibility := x.excluded_visibility
  gc_parents := x.gc_parents.map fun p => ⟨p.base,p.words⟩
  gc_dead_globals := x.gc_dead_globals
  undefined_assigned := x.undefined_assigned
  script_sections := x.script_sections
  cross_ref_sections := x.cross_ref_sections.map fun c =>
    ⟨c.symbols,c.named,c.common.map target,c.tls_common.map target⟩
  debug_unwraps := vector (fun d => ⟨d.file,d.offset,d.real⟩) x.debug_unwraps

def binding (x : Resolution σ) (lost : Nat → Nat → Bool) : BaldStage.Binding (Kept σ) :=
  ⟨x.globals.val,x.file_globals.val.map Slice.val,lost⟩

theorem columns (x : Resolution σ) (lost) :
    (resolution x).file_globals = x.file_globals ∧
    (resolution x).globals.val.map (fun g => definition g.def) =
      (binding x lost).globals.map (fun g => g.def) := by
  refine ⟨rfl,?_⟩
  simp [resolution,vector,binding,List.map_map,Function.comp_def,global,roundtrip]

#print axioms roundtrip
#print axioms columns
end LinkReference.Equivalence.DriverProviderTables
