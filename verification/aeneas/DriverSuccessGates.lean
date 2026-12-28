import DriverSuccessGatesReturn

/-! Reach the input program from the actual fork and gather, before
using the GNU strong-provider theorem. No successful Stage.inputs,
bind, undefined, checked or driver result is an input. -/
namespace LinkReference.Equivalence.DriverSuccessGates
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverDiagnosedBinder DriverDiagClosed DriverDiagnoseJoin
open DriverProductionObserve (Native)
open DriverProductionRoot (Front calls between)
open DriverProductionRefusal (Job Projection stages)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open BindFinish DriverResolvedStrong
open bald_resolve_walk (Occurs)
open bald_resolve_assign (Tabled Three At)
open bald_resolve_shard_state (ShardLists)
open DriverProductionEligibility (ShardTable)
open BaldStage (Parsed Match)
open Relr.Elf.Objects (FileInfo)
open SystemLink SystemLink.Meaning SystemLink.Stages
variable {σ ρ α β δ : Type} [bald_resolve_assign.Foreign σ] [bald_resolve_walk.Foreign ρ]
  [SharedTypes.Foreign α] [bald_resolve_shard_state.Foreign β] [Foreign δ]
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
  {inputs : bald_resolve_walk.Inputs (σ := ρ)} {on : Nat → bald_resolve_walk.Contents} {infos : Nat → FileInfo}
  {route : List Nat → Nat} {base : Nat → Nat} {m : Match}
  {read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ρ) → List Nat}
  {shown : Nat → Nat → Option (Walk.Global (σ := ρ))}
  {tables : List (ShardTable β)} {lists : ShardLists}
  {e : Entry δ β} {rest : Res δ} {ops : Methods ρ}


variable {i : BaldStage.Inner} {ε G P R D L : Type}
  (src : Readers i α δ β) (k : Carrier δ ε P R D)
  (n : Native (i.types α) ε G P R D L) (front : Front (i.types α))
  (tail : LinkRoutes.Calls (i.types α)) (group : G) (pop : P)
  (prep : DriverProductionObserve.Prepared (calls front tail) (n.settings group) (n.objects pop))
  {fs : CoreLink.Files} {args paths : List String}
  {batch : DriverProductionRoot.Inputs (Parsed α)}

def stage (j : Job δ) : DriverProductionRoot.Program (i.types α) :=
  ⟨n.settings group,n.objects pop,binding src.convert j,kept (src.masks prep.dropped)⟩

theorem reached (cmd : front.command fs args = some (n.settings group,paths))
    (opened : DriverProductionRoot.expand front fs (n.settings group) paths = some batch)
    (files : n.objects pop = batch.map (·.object))
    (fork : Forks src k n front tail group pop prep e)
    (readJob : e.read = some (e.bound rest lists)) :
    LinkRoutes.Stage.inputs (calls front (table src tail)) fs args =
      some (stage src n front tail group pop prep (e.bound rest lists)) := by
  have start := DriverProductionRoot.inputs front (table src tail) cmd opened prep.off
  change LinkRoutes.Stage.inputs _ _ _ = _ at start
  rw [start]
  have d : tail.comdat (n.settings group) (n.objects pop) = some prep.dropped := prep.comdat
  have g : tail.globals (n.settings group) (n.objects pop) = some prep.shards := prep.globals
  have entry : src.entry (n.settings group) (n.objects pop) prep.dropped
      (tail.winners (n.settings group) (n.objects pop) prep.dropped prep.shards) = some e :=
    fork.entry
  change n.objects pop = batch.map DriverProductionRoot.Raw.object at files
  erw [← files]
  simp only [table,d,g,Option.bind_eq_bind,Option.bind,entry,readJob,
    Option.pure_def]
  rfl

variable {o : SystemLink.Options} {xs : List Input} {named : List Nat}
  {c : Choosing} {p : Selection} {other : Chosen}
  {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}

theorem driver [bald_resolve_assign.Calls σ] {τ : Type}
    [bald_resolve_bind_undefined.Foreign τ] [bald_resolve_bind_undefined.Calls τ]
    {O S : Type} {inst : bald_resolve_assign.order.Others (σ := σ) O}
    {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} {marks : List Nat → Prop}
    (cmd : front.command fs args = some (n.settings group,paths))
    (opened : DriverProductionRoot.expand front fs (n.settings group) paths = some batch)
    (loaded : n.load group = .ok pop)
    (fork : Forks src k n front tail group pop prep e)
    (job : src.pick (program src n front tail group pop prep (e.bound rest lists)) = some e)
    (fields : e.fields e.mid e.symbols.deref lists = ok rest)
    (objects : Inputs (n.settings group) (n.objects pop) (e.bound rest lists))
    (q : Path δ) (path : src.path (e.bound rest lists) = q) {aliased restored : Res δ}
    (later : Later q (e.bound rest lists) aliased restored) (gc : (n.settings group).gc = false)
    (opts : Ordinary o) (search : (request o).choose xs = .ok c)
    (selection : Chosen.choose o xs named = .ok p)
    (order : batch.map (·.path) = (c.files.map (·.path)).toList)
    (files : (n.objects pop) = batch.map (·.object))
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
    (carried : Carried spell r.2.2.1.val inputs on base (n.objects pop) (binding src.convert (e.bound rest lists)))
    (policy : inputs.policy.lld_duplicates = false) (small : ∀ n, route n < 16)
    (direct : ∀ sh < 16, DirectRows inputs (on sh) infos (n.objects pop) m
      (batch.map (·.bytes)) c.files)
    (occurs : ∀ sh < 16, Occurs inputs (on sh) infos route sh)
    (jobs : ∀ sh < 16, WalkJob inputs (on sh) infos read (shown sh))
    (within : ∀ sh n h, shown sh n = some h → sh < 16)
    (providers : Providers c p other infos)
    (schedule : Schedule jobs ops e.mid)
    (ordered : ∀ f < inputs.files.val.length, LinkObjects.orderedBindings (infos f) = true)
    (suffix : ∀ (file : Std.Usize) u, (n.objects pop)[file.val]? = some u →
      ∀ t a occ t', ops.table.number t file a = ok (occ,t') → u.file.first_global.val ≤ occ.symbol.val)
    (ids : Gathered (e.bound rest lists) gs.val.length tables e.mid.deref lists) :
    let j := e.bound rest lists
    let installed := native src k n
    let x := stage src n front tail group pop prep j
    installed.load group = .ok pop ∧
    LinkRoutes.Stage.inputs (calls front (table src tail)) fs args = some x ∧
    Delivered src k n front tail group pop prep j restored ∧
    Return e q j restored ∧ Slots (program src n front tail group pop prep j) j restored ∧
    @Success δ _ q.installed (actual j restored) ∧
    invoke e q j e.resolve = ok (some (.ok (.Ok (),restored,writeback restored))) := by
  let j := e.bound rest lists
  obtain ⟨_,readJob⟩ := assembled e rest lists ids.gather fields
  have start := reached src k n front tail group pop prep cmd opened files fork readJob
  have same := projection src.convert (n.settings group) (n.objects pop) j
    (src.masks prep.dropped) fork.discarded objects
  let x := stage src n front tail group pop prep j
  obtain ⟨_,_,_,ret,out,slots,_,invokeOk,_⟩ := DriverDiagnosedBinder.driver
    (i := between (i.types α)) (α := α) (calls := calls front (table src tail))
    (x := x) (pick := src.pick) (ops := ops) (batch := batch)
    start job fields same q later gc id id opts search selection order files static_
    handled finds idle few tabled joined bounds free forced ran carried policy small
    direct occurs jobs within providers schedule ordered suffix ids
  exact ⟨loaded,start,gates src k n front tail group pop prep e rest lists restored
    fork readJob job q path ret out.early out.success,ret,slots,out.success,invokeOk⟩

#print axioms reached
#print axioms driver
end LinkReference.Equivalence.DriverSuccessGates
