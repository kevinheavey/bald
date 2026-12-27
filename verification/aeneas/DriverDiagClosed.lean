import DriverDiagClosedGate
import DriverDiagClosedWalk
import DriverProductionRoot

/-! The reached GNU success arm, up to the first operation after live
undefined diagnosis. The driver supplies a diagnostic job for the very
program whose files and binding are carried out of the resolver. -/
namespace LinkReference.Equivalence.DriverDiagClosed
open Aeneas Aeneas.Std Result BindFinish DriverResolvedStrong
open bald_undefined_diagnose DriverProductionRefusal
open bald_resolve_walk (Inputs Occurs)
open bald_resolve_assign (Tabled Three At)
open bald_resolve_shard_state (ShardLists ShardOut)
open DriverProductionEligibility (ShardTable Assembly)
open BaldStage (Parsed Match)
open Relr.Elf.Objects (FileInfo)
open SystemLink SystemLink.Meaning SystemLink.Stages
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {σ ρ α β δ : Type} [bald_resolve_assign.Foreign σ] [bald_resolve_walk.Foreign ρ]
  [SharedTypes.Foreign α] [bald_resolve_shard_state.Foreign β] [Foreign δ]
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
  {inputs : Inputs (σ := ρ)} {on : Nat → bald_resolve_walk.Contents} {infos : Nat → FileInfo}
  {route : List Nat → Nat} {base : Nat → Nat} {m : Match}
  {read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ρ) → List Nat}
  {shown : Nat → Nat → Option (Walk.Global (σ := ρ))}
  {tables : List (ShardTable β)} {out : Slice (ShardOut (σ := β))} {lists : ShardLists}
  {j : Job δ}

/-- Reconstruct the eligibility handoff from the existing two projections.
The tag comparison needs the static fragment, since last also maps a
dynamic definition to WeakUndef. -/
theorem transport {a : BaldStage.Program α} {first} {final : List (Assign.Global (σ := σ))}
    (carried : Carried spell final inputs on base a.files a.binding)
    (same : Projection a j) (ids : Gathered j first tables out lists)
    (defined : ∀ g ∈ final, Defined g) : Assembly first lists final j.res := by
  have size := same.size.trans carried.size
  refine ⟨size,?_,by rw [← size]; exact ids.indices⟩
  intro i g hit
  obtain ⟨u,slot,rank,_,_,tag⟩ := same.globals i g hit
  have lt : i < final.length := by rw [← size]; exact (List.getElem?_eq_some_iff.mp hit).1
  have row := List.getElem?_eq_getElem lt
  obtain ⟨defn,level,_⟩ := carried.global _ _ _ row slot
  refine ⟨_,row,rank.symm.trans level,?_⟩
  rw [← tag,defn]
  rcases (defined _ (List.mem_of_getElem? row)).2 with linker | ⟨s,section_⟩
  · simp [linker,last]
  · simp [section_,last]

/-- Inspect every row, including rows skipped by both candidate loops. -/
def Skipped (j : Job δ) [Calls δ] : Prop :=
  ∀ g ∈ j.res.globals.val, bald_undefined_collect.candidates.needs_definition g
    ⟨j.args.relocatable,false,false,false⟩ = ok false

/-- A result on the actual post-binding tables. The tail may be arbitrary.
Both the ID check and the row check follow from earlier operations. -/
theorem diagnose [Calls δ] {a : BaldStage.Program α} {first} {final : List (Assign.Global (σ := σ))}
    (carried : Carried spell final inputs on base a.files a.binding)
    (same : Projection a j) (ids : Gathered j first tables out lists)
    (few : first < 2^32) (grown : first ≤ final.length) (defined : ∀ g ∈ final, Defined g)
    (required : DriverPositiveDiag.EmptyRequired δ) (gnu : j.args.ld_lld = false)
    (empty : j.args.require_defined.val = []) :
    Success j ∧ Skipped j ∧ ∀ g ∈ j.res.globals.val, g.rank = 3#u8 := by
  have assembly := transport carried same ids defined
  have all : ∀ g ∈ j.res.globals.val, g.rank = 3#u8 := by
    intro g mem
    obtain ⟨i,hit⟩ := List.getElem?_of_mem mem
    obtain ⟨_,slot,rank,_⟩ := assembly.copy i g hit
    exact rank.trans (defined _ (List.mem_of_getElem? slot)).1
  have valid := DriverProductionEligibility.valid ids.placed (by rw [ids.size]; exact few)
    ids.gather (final := final) (res := j.res) (by rw [ids.size]; exact assembly)
    (by rw [ids.size]; exact grown)
  have ready : DriverProductionEligibility.ready j.res = true := by
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,
      List.all_eq_true.mpr fun id mem => decide_eq_true (valid id mem)⟩
    intro g mem
    apply (DriverProductionEligibility.clear_iff g).mpr
    rw [all g mem]
    simp
  exact ⟨success ⟨required,gnu,same.fixed,same.exe,empty,ready⟩,
    fun _ mem => DriverProductionEligibility.skipped ready mem _,all⟩

variable {i : Between} {calls : LinkRoutes.Calls (stages i α).types}
  {x : LinkRoutes.Program (stages i α).types} {pick : BaldStage.Program α → Option (Job δ)}
  {fs : CoreLink.Files} {args : List String}
  {o : SystemLink.Options} {xs : List Input} {named : List Nat}
  {c : Choosing} {p : Selection} {other : Chosen}
  {batch : DriverProductionRoot.Inputs (Parsed α)}
  {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}

/-- No supplied home, final rank, ready check, candidate list or Rust
completion. The same shard witnesses drive the report and diagnosis.
The conclusion leaves the rest of scan as a computation. -/
theorem driver [Calls δ] [bald_resolve_assign.Calls σ] {τ : Type}
    [bald_resolve_bind_undefined.Foreign τ] [bald_resolve_bind_undefined.Calls τ]
    {O S : Type} {inst : bald_resolve_assign.order.Others (σ := σ) O}
    {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} {marks : List Nat → Prop}
    (reached : LinkRoutes.Stage.inputs calls fs args = some x)
    (job : pick (program x) = some j) (same : Projection (program x) j)
    (required : DriverPositiveDiag.EmptyRequired δ) (gnu : j.args.ld_lld = false)
    (empty : j.args.require_defined.val = [])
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
    (providers : Providers c p other infos) (ids : Gathered j gs.val.length tables out lists) :
    let result := report (batch.map (·.path)) (program x).files (program x).binding other
    let adapter := fromRoot (i := i) pick
    let next := connect calls adapter
    result.moved p = [] ∧ (result.conditions p)[2]? = some ("definitions",true) ∧
    Success j ∧ Skipped j ∧ (∀ g ∈ j.res.globals.val, g.rank = 3#u8) ∧
    LinkRoutes.Stage.inputs next fs args = some x ∧ run calls adapter x = .ok () ∧
    next.undefined x.settings x.files x.binding x.live = some () ∧
    (driven next).scan x = LinkRoutes.Stage.slots next x (LinkRoutes.Stage.last next x) := by
  obtain ⟨walk,grown,defined⟩ := settled static_ handled finds idle few tabled joined bounds free
    forced ran carried policy small direct occurs (fun sh lt => (jobs sh lt).reached) within providers
  obtain ⟨yes,skip,all⟩ := diagnose carried same ids (by omega) grown defined required gnu empty
  refine ⟨?_,?_,yes,skip,all,yes.gate (read := fromRoot pick) reached job⟩
  all_goals
    rw [files] at walk ⊢
    obtain ⟨_,moved,condition⟩ := DriverResolvedStrong.definitions batch (·.path) (·.bytes)
      (·.object) opts search selection paths walk other providers.used
    assumption

#print axioms transport
#print axioms diagnose
#print axioms driver
end LinkReference.Equivalence.DriverDiagClosed
