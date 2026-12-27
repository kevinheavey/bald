import DriverFinishFieldsMoves
import DriverDiagnosedBinderSlots

/-! Normal GNU constructor projection. The collected Mid in Entry is just
shard_out. Retain the other merge inputs separately. The two extractions
use different Foreign dictionaries, so transport opaque leaves by type
equality and translate the public enums and records field for field. -/
namespace LinkReference.Equivalence.DriverFinishFields
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverDiagnosedBinder DriverBinderResult
open bald_resolve_shard_state (ShardLists)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {σ δ β O : Type} [bald_resolve_assign.Foreign σ]
  [Foreign δ] [bald_resolve_shard_state.Foreign β]

structure Copies (σ δ β : Type) [bald_resolve_assign.Foreign σ]
    [Foreign δ] [bald_resolve_shard_state.Foreign β] where
  short : bald_resolve_shard_state.bald_global_name.ShortBytes (σ := β) =
    bald_resolve_assign.bald_global_name.ShortBytes (σ := σ)
  bytes : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) =
    bald_global_name.ShortBytes (σ := δ)
  key : bald_resolve_assign.bald_input_name.NameHashKeys (σ := σ) =
    bald_input_name.NameHashKeys (σ := δ)
  entry : bald_resolve_assign.bald_resolve_names.ShardEntry (σ := σ) =
    bald_resolve_names.ShardEntry (σ := δ)
  keyed : bald_resolve_assign.bald_resolve_names.KeyedNames (σ := σ) =
    bald_resolve_names.KeyedNames (σ := δ)
  shard : bald_resolve_shard_state.bald_resolve_names.ShardEntry (σ := β) =
    bald_resolve_assign.bald_resolve_names.ShardEntry (σ := σ)

def vector {A B : Type} (f : A → B) (v : alloc.vec.Vec A) : alloc.vec.Vec B :=
  alloc.vec.Vec.from (v.val.map f) (by simp)

def global (c : Copies σ δ β) (g : BindFinish.Assign.Global (σ := σ)) :
    bald_resolve_types.Global (σ := δ) where
  «name» := cast c.bytes g.name
  strong := g.strong
  «def» := definition g.def
  rank := g.rank
  undef_type := g.undef_type
  visibility := g.visibility
  tls := g.tls
  lost_copy := match g.lost_copy with
    | .None => .None
    | .Strong => .Strong
    | .Unique => .Unique
    | .Weak => .Weak
  version_alias := g.version_alias
  variant_cc := g.variant_cc
  unique := g.unique

def index (c : Copies σ δ β) (ix : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ)) :
    bald_resolve_names.NameIndex (σ := δ) :=
  ⟨vector (List.map (cast c.entry)) ix.maps,ix.keyed.map (cast c.keyed)⟩

abbrev Ids := alloc.vec.Vec Std.U32
abbrev Pairs := alloc.vec.Vec (Slice Std.U8 × Slice Std.U8)

/-- Observations of Rest after the callbacks. For the static route the
orphan check is skipped and Pending is empty. The installer and classifier
are outside this projection. Neither can supply the returned global table,
values, keys, name maps, COMMON bit, tail or any defaulted field here. -/
structure Rest where
  files : alloc.vec.Vec (Slice Std.U32)
  undefined : Ids
  history : alloc.vec.Vec bald_resolve_types.PositionalHistory
  candidates : Ids
  dynamicCandidates : Ids
  defined : Ids
  renamed : Pairs
  aliases : Pairs
  aliasIds : Ids
  strong : Ids
  absolute : Ids
  originals : std.collections.hash.map.HashMap Std.U32 bald_resolve_types.Definition
  provides : bald_resolve_types.ProvideActivation
  locals : std.collections.hash.set.HashSet Std.U32

structure Inputs (σ δ β O : Type) [bald_resolve_assign.Foreign σ] [Foreign δ]
    [bald_resolve_shard_state.Foreign β] where
  copy : Copies σ δ β
  arena : bald_resolve_assign.bald_input_storage.LinkArena (σ := σ)
  keyed : Option (bald_resolve_assign.bald_resolve_names.KeyedNames (σ := σ))
  tables : List (DriverProductionEligibility.ShardTable β)
  fits : (tables.flatMap (·.val)).length ≤ Std.Usize.max
  keys : bald_resolve_assign.bald_input_name.NameHashKeys (σ := σ)
  plan : bald_resolve_assign.order.Plan
  start : Mid β → Slice DriverBinderResult.Symbol → ShardLists → O
  read : O → Rest

abbrev Settled (σ O : Type) [bald_resolve_assign.Foreign σ] :=
  bald_resolve_assign.bald_input_storage.LinkArena (σ := σ) ×
  bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) ×
  alloc.vec.Vec (BindFinish.Assign.Global (σ := σ)) × bald_resolve_assign.bald_resolve_types.GlobalValues × O

variable (a : Inputs σ δ β O) (r : Settled σ O)

def assigned (c : Copies σ δ β)
    (g : bald_resolve_shard_state.bald_resolve_types.Global (σ := β)) :
    BindFinish.Assign.Global (σ := σ) where
  «name» := cast c.short g.name
  strong := g.strong
  «def» := match g.def with
    | .Section t => .Section ⟨t.file,t.sym⟩
    | .Common n k => .Common n k
    | .LinkerDefined => .LinkerDefined
    | .Absolute v n t w => .Absolute v n t w
    | .WeakUndef => .WeakUndef
    | .DeferredUndef => .DeferredUndef
    | .Dynamic u t n w => .Dynamic u t n w
    | .DiscardedCommon n => .DiscardedCommon n
  rank := g.rank
  undef_type := g.undef_type
  visibility := g.visibility
  tls := g.tls
  lost_copy := match g.lost_copy with
    | .None => .None
    | .Strong => .Strong
    | .Unique => .Unique
    | .Weak => .Weak
  version_alias := g.version_alias
  variant_cc := g.variant_cc
  unique := g.unique

/-- The disjoint slices in Placed order, before any GNU additions. -/
def Inputs.globals : alloc.vec.Vec (BindFinish.Assign.Global (σ := σ)) :=
  alloc.vec.Vec.from ((a.tables.flatMap (·.val)).map (assigned a.copy)) (by simpa using a.fits)

theorem merged : a.globals.val.length = (a.tables.flatMap (·.val)).length :=
  by simp [Inputs.globals]

def collected (mid : Mid β) : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) :=
  ⟨vector (fun sh => sh.map.map (cast a.copy.shard)) mid,a.keyed⟩

theorem collected_maps (mid : Mid β) :
    (collected a mid).maps.val = mid.val.map (fun sh => sh.map.map (cast a.copy.shard)) ∧
    (collected a mid).keyed = a.keyed := by simp [collected,vector]

def fixed (s : Rest) : Ids :=
  alloc.vec.Vec.from (s.absolute.val.mergeSort (fun x y => decide (x.val ≤ y.val)))
    (by simp)

/-- These same-typed operands are selected by the actual moves. In
particular reversing the undefined and start/stop sources is observable. -/
def ids (s : Rest) : String → Option Ids
  | "_298" => some s.defined
  | "_297" => some s.aliasIds
  | "_288" => some s.undefined
  | "_299" => some s.strong
  | "_302" => some (fixed s)
  | _ => none

def construct (lists : ShardLists) (starts aliases undef strong absolute : Ids) : Res δ :=
  let s := a.read r.2.2.2.2
  { lld_symbol_ranks := alloc.vec.Vec.new _
    lazy_definitions := alloc.vec.Vec.new _
    lazy_default_versions := alloc.vec.Vec.new _
    name_hash_keys := cast a.copy.key a.keys
    globals := vector (global a.copy) r.2.2.1
    values := r.2.2.2.1
    file_globals := s.files
    shards := index a.copy r.2.1
    start_stop_defined := starts
    start_stop_renamed := s.renamed
    linker_aliases := s.aliases
    defsym_aliases := aliases
    has_common := lists.has_common
    mixed_tls := !(s.candidates.val ++ s.dynamicCandidates.val).isEmpty
    undefined := undef
    undefined_tail := alloc.vec.Vec.len r.2.2.1
    positional_history := s.history
    strong_dynamic_references := strong
    absolute_assigned := fixed s
    fixed_assigned := absolute
    moving_absolute_assigned := alloc.vec.Vec.new _
    script_symbols := alloc.vec.Vec.new _
    dso_name_globals := alloc.vec.Vec.new _
    rejected_symbols := alloc.vec.Vec.new _
    active_script_provides := s.provides
    script_locals := s.locals
    inherited_version_nodes := none
    original_script_defs := s.originals
    discarded_dynamic_sizes := ⟨[]⟩
    excluded_visibility := none
    gc_parents := none
    gc_dead_globals := alloc.vec.Vec.new _
    undefined_assigned := alloc.vec.Vec.new _
    script_sections := none
    cross_ref_sections := none
    debug_unwraps := alloc.vec.Vec.new _ }

def result (lists : ShardLists) : Res δ :=
  let s := a.read r.2.2.2.2
  construct a r lists s.defined s.aliasIds s.undefined s.strong (fixed s)

def execute (lists : ShardLists) (args : List Source) : Option (Res δ) := do
  let (.empty :: .empty :: .empty :: .keys :: .localVar "_118" :: .localVar "_129" :: .localVar "_289" ::
       .localVar "_120" :: .localVar x :: .localVar "_300" :: .localVar "_296" :: .localVar y ::
       .flag "_123" :: .flag "_350" :: .localVar z :: .length :: .localVar "_291" :: .localVar w ::
       .cloned :: .localVar v :: .empty :: .empty :: .empty :: .rejected :: .localVar "_293.provides" ::
       .localVar "_293.locals" :: .absent :: .localVar "_293.originals" :: .discarded :: .absent :: .absent ::
       .empty :: .empty :: .absent :: .absent :: .empty :: []) := args | none
  let fetch := ids (a.read r.2.2.2.2)
  return construct a r lists (← fetch x) (← fetch y) (← fetch z) (← fetch w) (← fetch v)

theorem normalReturn (lists : ShardLists) :
    (decode Control_bald_resolve_run.data_fn_finish).bind (execute a r lists) =
      some (result a r lists) := by
  rw [decoded]
  rfl

#print axioms merged
#print axioms collected_maps
#print axioms normalReturn
end LinkReference.Equivalence.DriverFinishFields
