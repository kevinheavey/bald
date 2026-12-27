import DriverSavedCursorTransfer
import DriverRefusalWorkBounds
import DriverSavedCursorSteps
import DriverSavedCursorHooks
import DriverSavedCursorMoves

/-! The no-wrap GNU route, without version folding or orphans. Interpret
the checked moves on Rust values at the gather, settle and publication
boundaries. Normal calls, disjoint borrows, Vec and Default semantics,
with_arena invoking its closure and cross-extraction representations are
the correspondence boundary. This is not a semantics of arbitrary MIR. -/
open Aeneas Aeneas.Std Result BindFinish DriverResolvedStrong
namespace LinkReference.Equivalence.DriverSavedCursor
open DriverRefusalWork
open DriverRefusalJoined
open bald_resolve_shard_state (Placed ShardLists candidates_exact)
open DriverProductionRefusal DriverDiagClosed DriverRefusalWeak
open bald_resolve_assign (Tabled)
open bald_undefined_diagnose
open DriverGnuDomain.MissingPair (files)
open DriverProductionRoot.Bald (Types)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

variable {α δ ρ σ μ : Type} [SharedTypes.Foreign α] [Foreign δ] [Calls δ]
  [bald_resolve_walk.Foreign ρ] [bald_resolve_assign.Foreign σ]
  [bald_input_parse.Foreign μ] [bald_input_parse.Calls μ] [bald_input_parse.Quiet μ]
  [bald_input_parse.QuietTables μ] [bald_input_parse.QuietClasses μ]

def initial {O : Type} (core : O) (gs : alloc.vec.Vec (Row σ)) (lists : ShardLists) :
    State O := ⟨core,gs.val.length,lists.undefined⟩

/-- No assumed Cursor, starting or published vector equation, saved tail
equation or FinalCopy. Handoff and policy concern the constructed job. -/
theorem work (settings : LinkReference.Command.State → BaldStage.Settings)
    (i : BaldStage.Inner) (tail : LinkRoutes.Calls (Types i α)) (strip : Bool)
    {reader : DriverReadJoin.Reader μ α} (laws : DriverReadJoin.Contracts reader)
    {x : DriverProductionRoot.Program (Types i α)}
    (sel : LinkRoutes.Stage.inputs (front settings i reader tail) files (args strip) = some x)
    {b : DriverRefusalWeak.Batch ρ (project i x)}
    (unmodified : b.raw = (project i x).files.map (fun u => BaldStage.bytesOf u.file.data))
    [bald_resolve_assign.Calls σ] {τ O S : Type}
    [bald_resolve_bind_undefined.Foreign τ] [bald_resolve_bind_undefined.Calls τ]
    (f : ForeignSteps σ O) (core : O) (shell : Job δ) (other : Row σ → Output δ)
    {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} {marks : List Nat → Prop}
    {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
    {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}
    {keys : bald_resolve_assign.bald_input_name.NameHashKeys (σ := σ)}
    {plan : bald_resolve_assign.order.Plan} {arena shards values r base}
    {gs : alloc.vec.Vec (Assign.Global (σ := σ))}
    (static_ : bald_resolve_bind_undefined.Static inner rules)
    (gnu : rules.symbols.ld_lld = false) (weak : rules.symbols.weak_unresolved = false)
    {β : Type} [bald_resolve_shard_state.Foreign β]
    {tables : List (DriverProductionEligibility.ShardTable β)} {out : Slice (bald_resolve_shard_state.ShardOut (σ := β))} {lists : ShardLists}
    (placed : Placed 0 tables out.val) (gather : ShardLists.gather out = ok lists)
    (linked : DriverRefusalWork.Linked (cursor f) (initial core gs lists).fields.ids inner rules marks spell)
    (init : Starts b) (walk : Copies b base gs.val)
    (finds : bald_resolve_assign.Finds look spell keys) (idle : bald_resolve_assign.Idle (hooks f))
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (tabled : Tabled look spell shards gs.val) (joined : Joined spell b.read base b.shown gs.val)
    (encoded : ∀ sh n h g, b.shown sh n = some h → gs.val[base sh + n]? = some g → g.strong = h.strong)
    (bounds : plan.bounds = true) (free : plan.numbers.val = []) (noForced : plan.forced.val = [])
    (ran : bald_resolve_assign.order.settle (hooks f) arena shards gs values keys plan (initial core gs lists) = ok r)
    {a : DriverRefusalRows.Access δ} (handoff : DriverRefusalRows.Handoff reader a (project i x) (publish shell other r.2.2.1 r.2.2.2.2.fields))
    (published : DriverRefusalWeak.Published b base)
    (size : (project i x).binding.globals.length = r.2.2.1.val.length)
    (copy : ∀ (k : Nat) g u, r.2.2.1.val[k]? = some g → (project i x).binding.globals[k]? = some u →
      u.def = last g.def ∧ u.rank = g.rank ∧ u.strong = g.strong ∧ Spells u (spell g.name))
    (routed : ∀ sh k h, b.shown sh k = some h → sh < 16)
    (view : Policy rules (publish shell other r.2.2.1 r.2.2.2.2.fields)) (action : rules.undef_action = .Fail)
    (unresolved : rules.unresolved = .Default)
    (ranks : ((tables.flatMap (·.val)).map (·.rank)) = gs.val.map (·.rank)) :
    let j := (publish shell other r.2.2.1 r.2.2.2.2.fields)
    Transfers ∧ Operands ∧ EmptyApply ∧ DriverRefusalReturns.Work j ∧ Through j ∧ ResultForPair (project i x) j ∧
    j.res.undefined = lists.undefined ∧
    j.res.undefined_tail.val = j.res.globals.val.length ∧
    DriverRefusalReturns.indices j = (initial core gs lists).fields.ids ∧
    ∃ k, look r.2.1 (LinkReserved.ascii "_end") = some k ∧
      gs.val.length ≤ k ∧ k < j.res.undefined_tail.val ∧ k ∉ DriverRefusalReturns.indices j := by
  let j := (publish shell other r.2.2.1 r.2.2.2.2.fields)
  let s := initial core gs lists
  let c := cursor f
  have got := DriverRefusalWork.work settings i tail strip laws sel handoff unmodified
    static_ gnu weak c linked init walk finds idle few tabled joined encoded bounds free noForced
    ran published size copy routed view action unresolved placed gather rfl rfl rfl
    (moved shell other _ _) ranks
  refine ⟨transfers,operands,applyEmpty,got.1,through got.1,got.2,?_⟩
  have seen := selected settings i tail strip laws sel
  have rows := pair (b := b) (unmodified.trans seen.bytes)
  have size0 := congrArg List.length ranks
  simp only [List.length_map] at size0
  have once : (c.ids s).Nodup := by
    change (lists.undefined.val.map fun id => (show Std.U32 from id).val).Nodup
    exact (candidates_exact placed (by rw [size0]; omega) gather).2
  let active := c.atIds (c.ids s)
  have copied : Copied active inner rules marks spell := linked.copied once
  have delivered : Delivered active inner rules marks spell := Copied.delivered copied
  obtain ⟨unchanged,run',stays⟩ := settle c finds idle (BindFinish.binds static_ (handled delivered))
    (fields static_ gnu weak copied) few tabled free noForced ran
  have carried := carry rows.ordered published joined (by omega) size copy
  let t := produce (b := b) static_ gnu weak delivered finds (c.idle _ idle) few tabled
    joined encoded bounds free noForced run' carried handoff.same
  have sizeJ : j.res.globals.val.length = r.2.2.1.val.length := by simp [j,publish]
  have len : j.res.undefined_tail.val = r.2.2.1.val.length := by simp [j,publish]
  have same : j.res.undefined = lists.undefined := by
    apply alloc.vec.Vec.ext
    exact (List.map_injective_iff (f := fun n : Std.U32 => n.val)).mpr
      (fun _ _ h => UScalar.eq_of_val_eq h) unchanged
  have ids : DriverRefusalReturns.indices j = (initial core gs lists).fields.ids := by
    unfold DriverRefusalReturns.indices
    rw [sizeJ,len,Nat.sub_self,List.range'_zero,List.append_nil]
    exact unchanged
  obtain ⟨k,where_,old,upper⟩ := newEnd rows t routed
  refine ⟨same,len.trans sizeJ.symm,ids,k,where_,old,?_,?_⟩
  · change k < j.res.globals.val.length at upper
    change k < j.res.undefined_tail.val
    rwa [len,← sizeJ]
  · have exactIds := (candidates_exact placed (by rw [size0]; omega) gather).1
    change (initial core gs lists).fields.ids = _ at exactIds
    change k ∉ DriverRefusalReturns.indices j
    rw [ids,exactIds]
    intro mem
    obtain ⟨⟨g,i⟩,hit,rfl⟩ := List.mem_map.mp mem
    have lt := (List.getElem?_eq_some_iff.mp
      (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hit).1)).1
    rw [size0] at lt
    exact (Nat.not_lt_of_le old) lt

#print axioms work
end LinkReference.Equivalence.DriverSavedCursor
