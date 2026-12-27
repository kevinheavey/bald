import DriverFinishFieldsReturn
import DriverDiagnosedBinder

namespace LinkReference.Equivalence.DriverFinishFields
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverDiagnosedBinder DriverProductionRefusal DriverDiagClosed DriverDiagnoseJoin
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open BindFinish DriverResolvedStrong
open bald_resolve_walk (Occurs)
open bald_resolve_assign (Tabled Three At)
open bald_resolve_shard_state (ShardLists)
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
  {lists : ShardLists}
  {e : Entry δ β} {ops : Methods ρ}

variable {i : Between} {calls : LinkRoutes.Calls (stages i α).types}
  {x : LinkRoutes.Program (stages i α).types} {pick : BaldStage.Program α → Option (Entry δ β)}
  {fs : CoreLink.Files} {args : List String}
  {o : SystemLink.Options} {xs : List Input} {named : List Nat}
  {c : Choosing} {p : Selection} {other : Chosen}
  {batch : DriverProductionRoot.Inputs (Parsed α)}
  {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}

/-- Only the object and option part of Projection. No returned job. -/
structure Site (p : BaldStage.Program α) (e : Entry δ β) : Prop where
  gc : e.args.gc_sections = p.settings.gc
  fixed : e.args.pic = false
  exe : e.args.shared = false
  files : e.args.files.val.length = p.files.length
  slot : ∀ (k : Nat) o, e.args.files.val[k]? = some o →
    ∃ u, p.files[k]? = some u ∧ u.file.data = o.data ∧
      u.file.first_global = o.first_global ∧ u.file.symbols.val.map DriverProductionRefusal.symbol = o.symbols.val ∧
      u.file.sections.val.map header = o.sections.val
  kept : ∀ (f : Nat) o (s : Nat) sh mask, e.args.files.val[f]? = some o → o.sections.val[s]? = some sh →
    sh.sh_type = 1#u32 → sh.sh_flags = 6#u64 → e.args.discarded.val[f]? = some (some mask) →
    mask.val[s]? = some false → p.live f s = true

/-- Carried already supplies the definition, size, rank and strength
of the assignment output in the stage binding. Compare only the two
remaining observations against the settlement, before construction. -/
theorem project {p : BaldStage.Program α} {O : Type}
    (a : Inputs σ δ β O) (r : Settled σ O) (site : Site p e)
    (numbers : (a.read r.2.2.2.2).files.val.map (·.val) = p.binding.files)
    (visible : ∀ (k : Nat) g u, r.2.2.1.val[k]? = some g →
      p.binding.globals[k]? = some u → u.visibility = g.visibility)
    (defined : ∀ g ∈ r.2.2.1.val, Defined g)
    (carried : Carried spell r.2.2.1.val inputs on base p.files p.binding) :
    Projection p (job a e lists r) := by
  refine ⟨site.gc,site.fixed,site.exe,site.files,site.slot,numbers,?_,?_,site.kept⟩
  · rw [carried.size]
    exact (congrArg List.length (unchanged a lists r).1).trans (List.length_map _)
  intro k g h
  change (result a r lists).globals.val[k]? = some g at h
  rw [(unchanged a lists r).1,List.getElem?_map] at h
  obtain ⟨x,hit,rfl⟩ := Option.map_eq_some_iff.mp h
  have lt : k < p.binding.globals.length := by
    rw [carried.size]; exact (List.getElem?_eq_some_iff.mp hit).1
  have row := List.getElem?_eq_getElem lt
  obtain ⟨tag,rank,strong,_⟩ := carried.global k x _ hit row
  refine ⟨_,row,rank,strong,visible k x _ hit row,?_⟩
  change _ ↔ DriverDiagnosedBinder.definition x.def = .WeakUndef
  rw [tag]
  rcases (defined x (List.mem_of_getElem? hit)).2 with eq | ⟨_,eq⟩
  all_goals rw [eq]; simp [BindFinish.last,DriverDiagnosedBinder.definition]

#print axioms project

/-- The returned Resolution is fixed by the gathered mid and the very
settlement used for the GNU provider proof. The later calls now give
the static projection without a separate definition-copy assumption.
Gathered.indices is still a caller contract (see gnuFirst). -/
theorem driver [bald_resolve_assign.Calls σ] {τ : Type}
    [bald_resolve_bind_undefined.Foreign τ] [bald_resolve_bind_undefined.Calls τ]
    {O S : Type} {inst : bald_resolve_assign.order.Others (σ := σ) O}
    {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} {marks : List Nat → Prop}
    (reached : LinkRoutes.Stage.inputs calls fs args = some x)
    (picked : pick (program x) = some e)
    (a : Inputs σ δ β O) {r : Settled σ O}
    (ran : settle a inst e.mid e.symbols.deref lists = ok r)
    (site : Site (program x) e)
    (numbers : (a.read r.2.2.2.2).files.val.map (·.val) = (program x).binding.files)
    (visible : ∀ (k : Nat) g u, r.2.2.1.val[k]? = some g →
      (program x).binding.globals[k]? = some u → u.visibility = g.visibility)
    (q : Path δ) {aliased restored : Res δ}
    (later : Later q (job a e lists r) aliased restored) (gc : (program x).settings.gc = false)
    (coldBounds coldProvides : Res δ → Res δ)
    (opts : Ordinary o) (search : (request o).choose xs = .ok c)
    (selection : Chosen.choose o xs named = .ok p)
    (paths : batch.map (·.path) = (c.files.map (·.path)).toList)
    (files : (program x).files = batch.map (·.object))
    (static_ : bald_resolve_bind_undefined.Static inner rules)
    (handled : Handled inst inner rules marks spell)
    (finds : bald_resolve_assign.Finds look spell a.keys) (idle : bald_resolve_assign.Idle inst)
    (few : a.globals.val.length + 3 + a.plan.numbers.val.length + a.plan.forced.val.length < 2^32)
    (tabled : Tabled look spell (collected a e.mid) a.globals.val)
    (joined : Joined spell read base shown a.globals.val)
    (bounds : a.plan.bounds = true) (free : a.plan.numbers.val = [])
    (forced : ∀ n ∈ a.plan.forced.val.map bald_resolve_assign.written, ¬Three n →
      ∃ g, At look (collected a e.mid) a.globals.val n = some g)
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
      ∀ t y occ t', ops.table.number t file y = ok (occ,t') → u.file.first_global.val ≤ occ.symbol.val)
    (ids : Gathered (job a e lists r) a.globals.val.length a.tables e.mid.deref lists) :
    let b := install a inst e
    let j := job a e lists r
    let path := pathFor b q j later.script coldBounds coldProvides
    let summary := report (batch.map (·.path)) (program x).files (program x).binding other
    letI : Calls δ := path.installed
    let adapter := fromRoot (i := i) (fun u =>
      ((pick u).map (install a inst) >>= Entry.read) >>= arrive path)
    let next := connect calls adapter
    b.resolve = ok (.Ok j.res) ∧ b.read = some j ∧
    summary.moved p = [] ∧ (summary.conditions p)[2]? = some ("definitions",true) ∧
    lists.has_common = false ∧ Return b q j restored ∧ Outcome path j restored ∧
    Slots (program x) j restored ∧ Projection (program x) (actual j restored) ∧
    invoke b q j b.resolve =
      ok (some (.ok (.Ok (),restored,fun st => { restored with file_globals := st.file_globals }))) ∧
    adapter x = some (actual j restored) ∧ LinkRoutes.Stage.inputs next fs args = some x ∧
    run calls adapter x = .ok () ∧ next.undefined x.settings x.files x.binding x.live = some () ∧
    (driven next).scan x = LinkRoutes.Stage.slots next x (LinkRoutes.Stage.last next x) := by
  have found : (pick (program x)).map (install a inst) = some (install a inst e) := by
    rw [picked]; rfl
  obtain ⟨_,_,defined⟩ := settled static_ handled finds idle few tabled joined bounds free
    forced ran carried policy small direct occurs (fun sh lt => (jobs sh lt).reached) within providers
  have same := project (lists := lists) a r site numbers visible defined carried
  have h := DriverDiagnosedBinder.driver (pick := fun u => (pick u).map (install a inst))
    (ops := ops) (plan := a.plan) (rest := result a r lists)
    reached found (finish_ok a inst e lists r ran) same q later gc coldBounds coldProvides
    opts search selection paths files static_ handled finds idle few tabled joined bounds free forced
    ran carried policy small direct occurs jobs within providers schedule ordered suffix ids
  obtain ⟨resolved,readJob⟩ := reads a inst e lists r ids.gather ran
  obtain ⟨moved,condition,clear,ret,out,slots,project,tail⟩ := h
  exact ⟨resolved,readJob,moved,condition,clear,ret,out,slots,
    project (unchanged a lists r).2.1,tail⟩

#print axioms driver
end LinkReference.Equivalence.DriverFinishFields
