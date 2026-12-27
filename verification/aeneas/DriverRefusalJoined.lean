import DriverRefusalJoinedRoot

/-! One GNU command, one ordered pair, one settled binding and one
projected diagnostic job. No site, diagnostic verdict or global provider
property is required of the caller. -/
open Aeneas Aeneas.Std Result BindFinish DriverResolvedStrong
namespace LinkReference.Equivalence.DriverRefusalJoined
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

theorem refused (settings : LinkReference.Command.State → BaldStage.Settings)
    (i : BaldStage.Inner) (tail : LinkRoutes.Calls (Types i α)) (strip : Bool)
    {reader : DriverReadJoin.Reader μ α} (laws : DriverReadJoin.Contracts reader)
    {x : DriverProductionRoot.Program (Types i α)}
    (sel : LinkRoutes.Stage.inputs (front settings i reader tail) files (args strip) = some x)
    {pick : BaldStage.Program α → Option (Job δ)} {j : Job δ}
    (found : pick (project i x) = some j)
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
    (delivered : Delivered inst inner rules marks spell)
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
    {tables : List (DriverProductionEligibility.ShardTable β)} {out lists}
    (ids : Gathered j gs.val.length tables out lists)
    (ranks : ((tables.flatMap (·.val)).map (·.rank)) = gs.val.map (·.rank))
    (host : Std.Usize.max = 2^64 - 1) (returns : j.Returns) :
    let c := front settings i reader tail
    let adapter := fromRoot (i := layers i α) pick
    let calls := connect (i := stages (layers i α) α) c adapter
    Local (project i x) a j ∧ ¬ Nonempty (Hit j) ∧
      (∃ e, run (i := stages (layers i α) α) c adapter x = .error (some e)) ∧
      calls.undefined x.settings x.files x.binding x.live = none ∧
      (driven (i := stages (layers i α) α) calls).link files (args strip) = none := by
  have seen := selected settings i tail strip laws sel
  have pair := gnuPair (b := b) static_ gnu weak delivered finds idle few tabled joined
    encoded bounds free noForced ran published size copy handoff.same (unmodified.trans seen.bytes)
    routed view action unresolved ids ranks
  exact close settings i tail strip sel found seen handoff pair host returns

#print axioms refused
end LinkReference.Equivalence.DriverRefusalJoined
