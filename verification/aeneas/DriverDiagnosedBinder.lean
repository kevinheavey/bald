import DriverDiagnosedBinderSlots

/-! The strict GNU walk, the two Continue payloads and the installed
serial diagnosis. The job reader runs the same finish projection that
supplies the closure. No existential state is chosen at the guard. -/
namespace LinkReference.Equivalence.DriverDiagnosedBinder
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverProductionRefusal DriverDiagClosed DriverDiagnoseJoin
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open BindFinish DriverResolvedStrong
open bald_resolve_walk (Inputs Occurs)
open bald_resolve_assign (Tabled Three At)
open bald_resolve_shard_state (ShardLists)
open DriverProductionEligibility (ShardTable)
open BaldStage (Parsed Match)
open Relr.Elf.Objects (FileInfo)
open SystemLink SystemLink.Meaning SystemLink.Stages
variable {σ ρ α β δ : Type} [bald_resolve_assign.Foreign σ] [bald_resolve_walk.Foreign ρ]
  [SharedTypes.Foreign α] [bald_resolve_shard_state.Foreign β] [Foreign δ]
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
  {inputs : Inputs (σ := ρ)} {on : Nat → bald_resolve_walk.Contents} {infos : Nat → FileInfo}
  {route : List Nat → Nat} {base : Nat → Nat} {m : Match}
  {read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ρ) → List Nat}
  {shown : Nat → Nat → Option (Walk.Global (σ := ρ))}
  {tables : List (ShardTable β)} {lists : ShardLists}
  {e : Entry δ β} {rest : Res δ} {ops : Methods ρ}

variable {i : Between} {calls : LinkRoutes.Calls (stages i α).types}
  {x : LinkRoutes.Program (stages i α).types} {pick : BaldStage.Program α → Option (Entry δ β)}
  {fs : CoreLink.Files} {args : List String}
  {o : SystemLink.Options} {xs : List Input} {named : List Nat}
  {c : Choosing} {p : Selection} {other : Chosen}
  {batch : DriverProductionRoot.Inputs (Parsed α)}
  {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}

/-- The strong-provider proof and the COMMON proof share the same
indexed calls, ordered mid and gather. The two continuations may be
arbitrary, including overwrites of every field. -/
theorem driver [bald_resolve_assign.Calls σ] {τ : Type}
    [bald_resolve_bind_undefined.Foreign τ] [bald_resolve_bind_undefined.Calls τ]
    {O S : Type} {inst : bald_resolve_assign.order.Others (σ := σ) O}
    {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} {marks : List Nat → Prop}
    (reached : LinkRoutes.Stage.inputs calls fs args = some x)
    (job : pick (program x) = some e)
    (fields : e.fields e.mid e.symbols.deref lists = ok rest)
    (same : Projection (program x) (e.bound rest lists))
    (q : Path δ) {aliased restored : Res δ}
    (later : Later q (e.bound rest lists) aliased restored) (gc : (program x).settings.gc = false)
    (coldBounds coldProvides : Res δ → Res δ)
    (opts : Ordinary o) (search : (request o).choose xs = .ok c)
    (selection : Chosen.choose o xs named = .ok p)
    (paths : batch.map (·.path) = (c.files.map (·.path)).toList)
    (files : (program x).files = batch.map (·.object))
    (static_ : bald_resolve_bind_undefined.Static inner rules)
    (handled : Handled inst inner rules marks spell)
    {keys : bald_resolve_assign.bald_input_name.NameHashKeys (σ := σ)}
    (finds : bald_resolve_assign.Finds look spell keys) (idle : bald_resolve_assign.Idle inst)
    {plan : bald_resolve_assign.order.Plan} {arena shards values s r}
    {gs : alloc.vec.Vec (Assign.Global (σ := σ))}
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (tabled : Tabled look spell shards gs.val) (joined : Joined spell read base shown gs.val)
    (bounds : plan.bounds = true) (free : plan.numbers.val = [])
    (forced : ∀ n ∈ plan.forced.val.map bald_resolve_assign.written, ¬Three n →
      ∃ g, At look shards gs.val n = some g)
    (ran : bald_resolve_assign.order.settle inst arena shards gs values keys plan s = ok r)
    (carried : Carried spell r.2.2.1.val inputs on base (program x).files (program x).binding)
    (policy : inputs.policy.lld_duplicates = false) (small : ∀ n, route n < 16)
    (direct : ∀ sh < 16, DirectRows inputs (on sh) infos (program x).files m
      (batch.map (·.bytes)) c.files)
    (occurs : ∀ sh < 16, Occurs inputs (on sh) infos route sh)
    (jobs : ∀ sh < 16, WalkJob inputs (on sh) infos read (shown sh))
    (within : ∀ sh n h, shown sh n = some h → sh < 16)
    (providers : Providers c p other infos)
    (schedule : Schedule jobs ops e.mid)
    (ordered : ∀ f < inputs.files.val.length, LinkObjects.orderedBindings (infos f) = true)
    (suffix : ∀ (file : Std.Usize) u, (program x).files[file.val]? = some u →
      ∀ t a occ t', ops.table.number t file a = ok (occ,t') → u.file.first_global.val ≤ occ.symbol.val)
    (ids : Gathered (e.bound rest lists) gs.val.length tables e.mid.deref lists) :
    let j := e.bound rest lists
    let path := pathFor e q j later.script coldBounds coldProvides
    let result := report (batch.map (·.path)) (program x).files (program x).binding other
    letI : Calls δ := path.installed
    let adapter := fromRoot (i := i) (fun a => (pick a >>= Entry.read) >>= arrive path)
    let next := connect calls adapter
    result.moved p = [] ∧ (result.conditions p)[2]? = some ("definitions",true) ∧
    lists.has_common = false ∧ Return e q j restored ∧ Outcome path j restored ∧
    Slots (program x) j restored ∧
    (rest.globals.val.map (·.def) = r.2.2.1.val.map (fun a => definition a.def) →
      Projection (program x) (actual j restored)) ∧
    invoke e q j e.resolve =
      ok (some (.ok (.Ok (),restored,fun st => { restored with file_globals := st.file_globals }))) ∧
    adapter x = some (actual j restored) ∧
    LinkRoutes.Stage.inputs next fs args = some x ∧ run calls adapter x = .ok () ∧
    next.undefined x.settings x.files x.binding x.live = some () ∧
    (driven next).scan x = LinkRoutes.Stage.slots next x (LinkRoutes.Stage.last next x) := by
  let j := e.bound rest lists
  let path := pathFor e q j later.script coldBounds coldProvides
  have numberedRows := numbered (ops := ops) (direct 0 (by decide)) ordered suffix
  have runs := walked jobs schedule
  obtain ⟨resolved,readJob⟩ := assembled e rest lists ids.gather fields
  have clear := DriverBinderResult.noCommon numberedRows runs
    (fields := e.fields) (symbols := e.symbols) resolved
  have prior := earlier e q j aliased restored later clear coldBounds coldProvides
  have picked : (fun a => pick a >>= Entry.read) (program x) = some j := by
    change (pick (program x) >>= Entry.read) = _
    rw [job]
    exact readJob
  obtain ⟨moved,condition,out,gate⟩ := DriverDiagnoseJoin.driver
    (pick := fun a => pick a >>= Entry.read) reached picked same path prior gc opts search
    selection paths files static_ handled finds idle few tabled joined bounds free forced ran carried
    policy small direct occurs jobs within providers ids
  have delivered := returned e q j aliased restored (ops := ops) numberedRows runs resolved later
    same.fixed same.exe (same.gc.trans gc) (a := coldBounds) (b := coldProvides) out
  obtain ⟨_,_,defined⟩ := settled static_ handled finds idle few tabled joined bounds free
    forced ran carried policy small direct occurs (fun sh lt => (jobs sh lt).reached) within providers
  have rows := slots (DriverDiagClosed.transport carried same ids defined) defined same out
  exact ⟨moved,condition,clear,delivered,out,rows,
    fun h => rows.project same (copied (r := rest) defined h),
    Return.invoke e q j restored delivered later.script later.empty,gate⟩

#print axioms driver
end LinkReference.Equivalence.DriverDiagnosedBinder
