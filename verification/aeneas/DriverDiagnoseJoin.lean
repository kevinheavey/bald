import DriverDiagClosed
import DriverQuietRequiredDiag
import DriverResolutionState

/-! Compose the strong-provider proof at resolve_finish with the projected
mutable calls and the serial live diagnostic. The root reader picks the
*incoming* job. We discharge the gate on the job returned by the fold. -/
namespace LinkReference.Equivalence.DriverDiagnoseJoin
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverProductionRefusal DriverDiagClosed DriverResolutionState
open DriverQuietRequired (Policy policyTypes)
open _root_.bald_dso_selection_policy.required (RequiredSymbols)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The same policy world supplies the constructor and the installed
check. Keep the rest of the diagnostic environment unchanged. -/
structure Path (δ : Type) [Foreign δ] where
  base : Calls δ
  policy : @_root_.bald_dso_selection_policy.Calls (Policy δ) policyTypes
  elf : _root_.bald_dso_selection_policy.bald_args_elf.ElfArgs (σ := Policy δ)
  dsos : Slice (_root_.bald_dso_selection_policy.bald_dynamic.SharedObject (σ := Policy δ))
  allocate : Bool
  print : Bool
  finish : BinderCalls δ
  sites : ProjectedCalls δ

section
variable {δ : Type} [Foreign δ] (q : Path δ) (j : Job δ)
  (aliased restored : bald_undefined_diagnose.bald_resolve_types.Resolution (σ := δ))

abbrev Path.installed (p : Path δ) := DriverQuietRequired.install p.base p.policy

def names :=
  @RequiredSymbols.new (Policy δ) _ q.policy q.elf q.dsos >>= @RequiredSymbols.early (Policy δ) _

def arguments : UndefinedDiagnosticInputs (σ := δ) :=
  { j.args with require_defined := Slice.new String }

def actual (r : bald_undefined_diagnose.bald_resolve_types.Resolution (σ := δ)) : Job δ :=
  { j with res := r, args := arguments j }

/-- Project normal returns. The site parameters are the shared diagnostic
inputs, with the name field computed once for this projection. Only the
diagnosis site in Rust reads that field. -/
def arrive : Option (Job δ) :=
  match (names q).match with
  | .ok ns => do
    let args := { j.args with require_defined := ns }
    let r ← fromBinder q.allocate q.print q.finish q.sites args j.res
    return { j with res := r, args := args }
  | _ => none

/-- Individual normal-return contracts at the projected call sites.
The reference check sees the outer Some even with no script. -/
structure Earlier : Prop where
  empty : q.elf.dynamic.require_defined.val = []
  gnu : j.args.ld_lld = false
  script : j.args.script = none
  noCommon : j.res.has_common = false
  bounds : q.finish.default_bounds j.res = j.res
  provides : q.finish.apply_common_provides j.res = j.res
  install : q.finish.install j.res = j.res
  aliasCall : q.sites.discarded_alias_values (arguments j) j.res = some aliased
  aliases : Writes AliasWrite j.res aliased
  common : q.allocate = true → q.sites.discard_common (arguments j) aliased = some aliased
  referenceCall : q.sites.check_script_discarded_references (arguments j) false
    (some none) aliased = some restored
  references : Writes RestoreWrite aliased restored
  dynamic : q.sites.bind (arguments j) restored = some restored
  lto : q.sites.check (arguments j) none restored = some ()

/-- The global vector may change. Every slot retains rank three and
the file-global writeback frames the *returned* resolution. -/
structure Outcome : Prop where
  early : names q = ok (Slice.new String)
  original : ∀ g ∈ j.res.globals.val, g.rank = 3#u8
  binder : DriverPositiveDiag.ready j.res = true
  state : fromBinder q.allocate q.print q.finish q.sites (arguments j) j.res = some restored
  edits : Writes OrdinaryWrite j.res restored
  common : restored.has_common = false
  ranks : ∀ g ∈ restored.globals.val, g.rank = 3#u8
  read : arrive q j = some (actual j restored)
  skipped : @Skipped δ _ (actual j restored) q.installed
  success : @Success δ _ q.installed (actual j restored)
  live : (fromBinder q.allocate q.print q.finish q.sites (arguments j) j.res).map
    (fun r => names q >>= fun ns =>
      @diagnose_live_undefined δ _ q.installed .alone j.diagnostics r
        { j.args with require_defined := ns }) =
    some (ok (.Ok (),restored,fun later => { restored with file_globals := later.file_globals }))

theorem through (h : Earlier q j aliased restored)
    (fixed : j.args.pic = false) (exe : j.args.shared = false) (gc : j.args.gc_sections = false)
    (all : ∀ g ∈ j.res.globals.val, g.rank = 3#u8)
    (valid : ∀ id ∈ j.res.undefined.val, (show Std.U32 from id).val < j.res.globals.val.length) :
    Outcome q j restored := by
  let _ : Calls δ := q.installed
  have early : names q = ok (Slice.new String) :=
    (@DriverQuietRequired.early (Policy δ) _ q.policy q.elf q.dsos h.empty).2
  have required := DriverQuietRequired.installed q.base q.policy
  have tables : DriverPositiveDiag.ready j.res = true := by
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,
      List.all_eq_true.mpr fun id mem => decide_eq_true (valid id mem)⟩
    intro g mem
    apply (DriverProductionEligibility.clear_iff g).mpr
    rw [all g mem]
    simp
  obtain ⟨state,edits,common,clear,live⟩ := ordinary_resolution_preserved q.allocate q.print
    q.finish q.sites (arguments j) j.res aliased restored h.noCommon tables h.bounds
    h.provides h.install h.aliasCall h.aliases h.common h.referenceCall h.references h.dynamic
    h.lto required j.diagnostics h.gnu fixed exe h.script gc rfl
  have arrived : arrive q j = some (actual j restored) := by
    rw [arrive,early]
    change (fromBinder q.allocate q.print q.finish q.sites (arguments j) j.res).bind
      (fun r => some (actual j r)) = _
    rw [state]
    rfl
  refine ⟨early,all,tables,state,edits,common,?_,arrived,
    fun _ mem => DriverProductionEligibility.skipped clear mem _,
    success ⟨required,h.gnu,fixed,exe,rfl,clear⟩,?_⟩
  · intro g mem
    obtain ⟨i,hit⟩ := List.getElem?_of_mem mem
    obtain ⟨old,slot,edit⟩ := edits.slot i g hit
    have rank := all _ (List.mem_of_getElem? slot)
    rcases edit with (rfl | ⟨_,rfl⟩) | (rfl | ⟨_,s,v,rfl⟩)
    all_goals first | exact rank | rfl
  · rw [state,early]
    simp only [Option.map_some,bind_tc_ok]
    exact congrArg some live

/-- Transport the slot observations that survive finish back to the
original binding. A restored winner can have different visibility, so
we do not require a second Projection on the diagnostic job. -/
theorem Outcome.slots {α : Type} [SharedTypes.Foreign α] {a : BaldStage.Program α}
    (h : Outcome q j restored) (same : Projection a j) :
    restored.file_globals.val.map (fun row => row.val) = a.binding.files ∧
    restored.globals.val.length = a.binding.globals.length ∧
    ∀ (i : Nat) g, restored.globals.val[i]? = some g →
      ∃ b, a.binding.globals[i]? = some b ∧ b.rank = g.rank ∧ b.strong = g.strong ∧
        (b.visibility ≠ g.visibility → ∃ s, g.def = .Section s) := by
  refine ⟨?_,h.edits.size.trans same.size,?_⟩
  · exact (congrArg (fun r => r.file_globals.val.map (fun row => row.val)) h.edits.rest).trans
      same.numbers
  intro i g hit
  obtain ⟨old,slot,edit⟩ := h.edits.slot i g hit
  obtain ⟨b,row,rank,strong,vis,_⟩ := same.globals i old slot
  refine ⟨b,row,rank.trans ((h.original _ (List.mem_of_getElem? slot)).trans
    (h.ranks _ (List.mem_of_getElem? hit)).symm),?_⟩
  rcases edit with (rfl | ⟨_,rfl⟩) | (rfl | ⟨_,s,v,rfl⟩)
  · exact ⟨strong,fun ne => False.elim (ne vis)⟩
  · exact ⟨strong,fun ne => False.elim (ne vis)⟩
  · exact ⟨strong,fun ne => False.elim (ne vis)⟩
  · exact ⟨strong,fun _ => ⟨s,rfl⟩⟩

end

open BindFinish DriverResolvedStrong
open bald_resolve_walk (Inputs Occurs)
open bald_resolve_assign (Tabled Three At)
open bald_resolve_shard_state (ShardLists ShardOut)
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
  {tables : List (ShardTable β)} {out : Slice (ShardOut (σ := β))} {lists : ShardLists}
  {j : Job δ}

variable {i : Between} {calls : LinkRoutes.Calls (stages i α).types}
  {x : LinkRoutes.Program (stages i α).types} {pick : BaldStage.Program α → Option (Job δ)}
  {fs : CoreLink.Files} {args : List String}
  {o : SystemLink.Options} {xs : List Input} {named : List Nat}
  {c : Choosing} {p : Selection} {other : Chosen}
  {batch : DriverProductionRoot.Inputs (Parsed α)}
  {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}

/-- Read the binder job once. The guard receives the state returned
by the finish projection, including alias and reference edits. -/
theorem driver [bald_resolve_assign.Calls σ] {τ : Type}
    [bald_resolve_bind_undefined.Foreign τ] [bald_resolve_bind_undefined.Calls τ]
    {O S : Type} {inst : bald_resolve_assign.order.Others (σ := σ) O}
    {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} {marks : List Nat → Prop}
    (reached : LinkRoutes.Stage.inputs calls fs args = some x)
    (job : pick (program x) = some j) (same : Projection (program x) j)
    (q : Path δ) {aliased restored : bald_undefined_diagnose.bald_resolve_types.Resolution (σ := δ)}
    (earlier : Earlier q j aliased restored) (gc : (program x).settings.gc = false)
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
    letI : Calls δ := q.installed
    let adapter := fromRoot (i := i) (fun a => pick a >>= arrive q)
    let next := connect calls adapter
    result.moved p = [] ∧ (result.conditions p)[2]? = some ("definitions",true) ∧
    Outcome q j restored ∧ adapter x = some (actual j restored) ∧
    LinkRoutes.Stage.inputs next fs args = some x ∧ run calls adapter x = .ok () ∧
    next.undefined x.settings x.files x.binding x.live = some () ∧
    (driven next).scan x = LinkRoutes.Stage.slots next x (LinkRoutes.Stage.last next x) := by
  let _ : Calls δ := q.installed
  obtain ⟨walk,grown,defined⟩ := settled static_ handled finds idle few tabled joined bounds free
    forced ran carried policy small direct occurs (fun sh lt => (jobs sh lt).reached) within providers
  have assembly := DriverDiagClosed.transport carried same ids defined
  have ranks : ∀ g ∈ j.res.globals.val, g.rank = 3#u8 := by
    intro g mem
    obtain ⟨k,hit⟩ := List.getElem?_of_mem mem
    obtain ⟨_,slot,rank,_⟩ := assembly.copy k g hit
    exact rank.trans (defined _ (List.mem_of_getElem? slot)).1
  have valid := DriverProductionEligibility.valid ids.placed (by rw [ids.size]; omega)
    ids.gather (final := r.2.2.1.val) (res := j.res) (by rw [ids.size]; exact assembly)
    (by rw [ids.size]; exact grown)
  have yes := through q j aliased restored earlier same.fixed same.exe (same.gc.trans gc) ranks valid
  have readJob : fromRoot (i := i) (fun a => pick a >>= arrive q) x = some (actual j restored) := by
    change (pick (program x) >>= arrive q) = _
    rw [job]
    exact yes.read
  refine ⟨?_,?_,yes,readJob,yes.success.gate reached readJob⟩
  all_goals
    rw [files] at walk ⊢
    obtain ⟨_,moved,condition⟩ := DriverResolvedStrong.definitions batch (·.path) (·.bytes)
      (·.object) opts search selection paths walk other providers.used
    assumption

#print axioms through
#print axioms Outcome.slots
#print axioms driver
end LinkReference.Equivalence.DriverDiagnoseJoin
