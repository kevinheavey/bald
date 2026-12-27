import DriverRefusalWorkOne
import DriverRefusalWorkBind
import DriverRefusalReturns

/-! Work at the GNU diagnostic from actual settlement. The ID projection
uses Rest's post-bounds cursor and the saved resolution length. In
particular the three new GNU globals need no candidate IDs. -/
open Aeneas Aeneas.Std Result BindFinish DriverResolvedStrong
namespace LinkReference.Equivalence.DriverRefusalWork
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

theorem work (settings : LinkReference.Command.State → BaldStage.Settings)
    (i : BaldStage.Inner) (tail : LinkRoutes.Calls (Types i α)) (strip : Bool)
    {reader : DriverReadJoin.Reader μ α} (laws : DriverReadJoin.Contracts reader)
    {x : DriverProductionRoot.Program (Types i α)}
    (sel : LinkRoutes.Stage.inputs (front settings i reader tail) files (args strip) = some x)
    {j : Job δ}
    {a : DriverRefusalRows.Access δ} (handoff : DriverRefusalRows.Handoff reader a (project i x) j)
    {b : DriverRefusalWeak.Batch ρ (project i x)}
    (unmodified : b.raw = (project i x).files.map (fun u => BaldStage.bytesOf u.file.data))
    [bald_resolve_assign.Calls σ] {τ O S : Type}
    [bald_resolve_bind_undefined.Foreign τ] [bald_resolve_bind_undefined.Calls τ]
    {inst : bald_resolve_assign.order.Others (σ := σ) O}
    {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} {marks : List Nat → Prop}
    {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
    {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}
    {keys : bald_resolve_assign.bald_input_name.NameHashKeys (σ := σ)}
    {plan : bald_resolve_assign.order.Plan} {arena shards values s r base}
    {gs : alloc.vec.Vec (Assign.Global (σ := σ))}
    (static_ : bald_resolve_bind_undefined.Static inner rules)
    (gnu : rules.symbols.ld_lld = false) (weak : rules.symbols.weak_unresolved = false)
    (cursor : Cursor inst) (linked : Linked cursor (cursor.ids s) inner rules marks spell)
    (init : Starts b) (walk : Copies b base gs.val)
    (finds : bald_resolve_assign.Finds look spell keys) (idle : bald_resolve_assign.Idle inst)
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (tabled : Tabled look spell shards gs.val) (joined : Joined spell b.read base b.shown gs.val)
    (encoded : ∀ sh n h g, b.shown sh n = some h → gs.val[base sh + n]? = some g → g.strong = h.strong)
    (bounds : plan.bounds = true) (free : plan.numbers.val = []) (noForced : plan.forced.val = [])
    (ran : bald_resolve_assign.order.settle inst arena shards gs values keys plan s = ok r)
    (published : DriverRefusalWeak.Published b base)
    (size : (project i x).binding.globals.length = r.2.2.1.val.length)
    (copy : ∀ (k : Nat) g u, r.2.2.1.val[k]? = some g → (project i x).binding.globals[k]? = some u →
      u.def = last g.def ∧ u.rank = g.rank ∧ u.strong = g.strong ∧ Spells u (spell g.name))
    (routed : ∀ sh k h, b.shown sh k = some h → sh < 16)
    (view : Policy rules j) (action : rules.undef_action = .Fail)
    (unresolved : rules.unresolved = .Default)
    {β : Type} [bald_resolve_shard_state.Foreign β]
    {tables : List (DriverProductionEligibility.ShardTable β)} {out : Slice (bald_resolve_shard_state.ShardOut (σ := β))} {lists : ShardLists}
    (placed : Placed 0 tables out.val) (gather : ShardLists.gather out = ok lists)
    (start : cursor.ids s = lists.undefined.val.map fun id => (show Std.U32 from id).val)
    (finish : (j.res.undefined.val.map fun id => (show Std.U32 from id).val) = cursor.ids r.2.2.2.2)
    (saved : j.res.undefined_tail = r.2.2.1.len)
    (final : FinalCopy r.2.2.1.val j)
    (ranks : ((tables.flatMap (·.val)).map (·.rank)) = gs.val.map (·.rank)) :
    DriverRefusalReturns.Work j ∧ ResultForPair (project i x) j := by
  have seen := selected settings i tail strip laws sel
  have rows := pair (b := b) (unmodified.trans seen.bytes)
  have size0 := congrArg List.length ranks
  simp only [List.length_map] at size0
  have once : (cursor.ids s).Nodup := by
    rw [start]
    exact (candidates_exact placed (by rw [size0]; omega) gather).2
  let active := cursor.atIds (cursor.ids s)
  have copied : Copied active inner rules marks spell := linked.copied once
  have delivered : Delivered active inner rules marks spell := Copied.delivered copied
  obtain ⟨unchanged,run',stays⟩ := settle cursor finds idle (BindFinish.binds static_ (handled delivered))
    (fields static_ gnu weak copied) few tabled free noForced ran
  have carried := carry rows.ordered published joined (by omega) size copy
  let t := produce (b := b) static_ gnu weak delivered finds (cursor.idle _ idle) few tabled
    joined encoded bounds free noForced run' carried handoff.same
  have ids : Rest j t.before.length tables out lists :=
    ⟨placed,gather,size0,finish.trans (unchanged.trans start)⟩
  have atEnd : j.res.undefined_tail.val = t.after.length := by
    rw [saved]
    change r.2.2.1.len.val = r.2.2.1.val.length
    simp
  obtain ⟨valid,unique⟩ := settledIds t ids atEnd
  refine ⟨⟨valid,unique,ordinary rows t init walk final routed stays⟩,?_⟩
  have room : j.res.globals.val.length < 2^32 := by
    rw [t.same.size,t.carried.size]
    exact t.room
  have files : j.args.files.val.length ≤ 2^32 := by
    rw [handoff.same.files,b.sizes]; exact (b.job 0 (by decide)).few
  have check := prefixOK t ids ranks
  obtain ⟨flag⟩ := DriverRefusalWeak.reference t rows.ordered rows.missing rows.absent short.1 short.2
  obtain ⟨entry,callee⟩ := rows.retains t
  exact ⟨DriverRefusalWeak.actual.2.2,entry,callee,⟨flag,view.strict gnu static_.relocatable action unresolved,
    check,room,files⟩,rows.binding t,rows.sources t routed,rows.incompatible t room⟩

#print axioms work

/-- Feed this same selection and settled job to the actual diagnostic
and root, leaving the separate table and primitive obligations explicit. -/
theorem refused (settings : LinkReference.Command.State → BaldStage.Settings)
    (i : BaldStage.Inner) (tail : LinkRoutes.Calls (Types i α)) (strip : Bool)
    {reader : DriverReadJoin.Reader μ α} (laws : DriverReadJoin.Contracts reader)
    {x : DriverProductionRoot.Program (Types i α)}
    (sel : LinkRoutes.Stage.inputs (front settings i reader tail) files (args strip) = some x)
    {j : Job δ}
    {a : DriverRefusalRows.Access δ} (handoff : DriverRefusalRows.Handoff reader a (project i x) j)
    {b : DriverRefusalWeak.Batch ρ (project i x)}
    (unmodified : b.raw = (project i x).files.map (fun u => BaldStage.bytesOf u.file.data))
    [bald_resolve_assign.Calls σ] {τ O S : Type}
    [bald_resolve_bind_undefined.Foreign τ] [bald_resolve_bind_undefined.Calls τ]
    {inst : bald_resolve_assign.order.Others (σ := σ) O}
    {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} {marks : List Nat → Prop}
    {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
    {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}
    {keys : bald_resolve_assign.bald_input_name.NameHashKeys (σ := σ)}
    {plan : bald_resolve_assign.order.Plan} {arena shards values s r base}
    {gs : alloc.vec.Vec (Assign.Global (σ := σ))}
    (static_ : bald_resolve_bind_undefined.Static inner rules)
    (gnu : rules.symbols.ld_lld = false) (weak : rules.symbols.weak_unresolved = false)
    (cursor : Cursor inst) (linked : Linked cursor (cursor.ids s) inner rules marks spell)
    (init : Starts b) (walk : Copies b base gs.val)
    (finds : bald_resolve_assign.Finds look spell keys) (idle : bald_resolve_assign.Idle inst)
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (tabled : Tabled look spell shards gs.val) (joined : Joined spell b.read base b.shown gs.val)
    (encoded : ∀ sh n h g, b.shown sh n = some h → gs.val[base sh + n]? = some g → g.strong = h.strong)
    (bounds : plan.bounds = true) (free : plan.numbers.val = []) (noForced : plan.forced.val = [])
    (ran : bald_resolve_assign.order.settle inst arena shards gs values keys plan s = ok r)
    (published : DriverRefusalWeak.Published b base)
    (size : (project i x).binding.globals.length = r.2.2.1.val.length)
    (copy : ∀ (k : Nat) g u, r.2.2.1.val[k]? = some g → (project i x).binding.globals[k]? = some u →
      u.def = last g.def ∧ u.rank = g.rank ∧ u.strong = g.strong ∧ Spells u (spell g.name))
    (routed : ∀ sh k h, b.shown sh k = some h → sh < 16)
    (view : Policy rules j) (action : rules.undef_action = .Fail)
    (unresolved : rules.unresolved = .Default)
    {β : Type} [bald_resolve_shard_state.Foreign β]
    {tables : List (DriverProductionEligibility.ShardTable β)} {out : Slice (bald_resolve_shard_state.ShardOut (σ := β))} {lists : ShardLists}
    (placed : Placed 0 tables out.val) (gather : ShardLists.gather out = ok lists)
    (start : cursor.ids s = lists.undefined.val.map fun id => (show Std.U32 from id).val)
    (finish : (j.res.undefined.val.map fun id => (show Std.U32 from id).val) = cursor.ids r.2.2.2.2)
    (saved : j.res.undefined_tail = r.2.2.1.len)
    (final : FinalCopy r.2.2.1.val j)
    (ranks : ((tables.flatMap (·.val)).map (·.rank)) = gs.val.map (·.rank))
    {pick : BaldStage.Program α → Option (Job δ)} (found : pick (project i x) = some j)
    (host : Std.Usize.max = 2^64 - 1) (t : DriverRefusalReturns.Tables j a)
    (primitives : DriverRefusalReturns.Primitives j) (empty : j.args.require_defined.val = []) :
    let c := front settings i reader tail
    let adapter := fromRoot (i := layers i α) pick
    let calls := connect (i := stages (layers i α) α) c adapter
    Local (project i x) a j ∧ ¬ Nonempty (Hit j) ∧
      (∃ e, run (i := stages (layers i α) α) c adapter x = .error (some e)) ∧
      calls.undefined x.settings x.files x.binding x.live = none ∧
      (driven (i := stages (layers i α) α) calls).link files (args strip) = none := by
  obtain ⟨valid,pair⟩ := work settings i tail strip laws sel handoff (b := b) unmodified
    static_ gnu weak cursor linked init walk finds idle few tabled joined encoded bounds free
    noForced ran published size copy routed view action unresolved placed gather start finish
    saved final ranks
  exact DriverRefusalReturns.refused settings i tail strip laws sel found handoff pair
    host t valid primitives empty

#print axioms refused
end LinkReference.Equivalence.DriverRefusalWork
