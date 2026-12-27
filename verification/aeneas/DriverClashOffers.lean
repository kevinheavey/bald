import DriverClashOffersPair
import DriverIndexedClash

/-! Instantiate the indexed worker at the two selected provider positions.
Only a reached globals result requires dispatch. The initial errors,
collection, resolution and final permutation stay those of the caller. -/
open Aeneas Aeneas.Std
namespace LinkReference.Equivalence.DriverClashOffers
open LinkRoutes DriverClashJoin DriverBindOrigins DriverProductionNames
open DriverNumberedOrigins DriverIndexedClash
open DriverGnuDomain (argv inv)
open DriverGnuDomain.Clash (files)
open DriverBoundPair (paths)
open DriverBindTables (inner install walk)
open DriverProductionRoot (Raw)
open bald_input_parse (KeysOf lookOf)
open bald_input_parse.DriverProductionCarry (Kept across)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {σ τ ρ δ K : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
  [reporter_walk.Foreign τ] [reporter_walk.Calls τ] [bald_resolve_shard_state.Foreign ρ]
  [bald_resolve_shards.Foreign δ] {i : BaldStage.Inner}
  {r : DriverReadJoin.Reader σ (Kept σ)}
  {settings : LinkReference.Command.State → BaldStage.Settings}
  {raw : List (Raw (DriverBindTables.Object σ))} {us : Slice (DriverBindTables.Object σ)}
  {keys : Keys} {keyOf : KeyFn K}
  {source : Nat → bald_resolve_shards.FileRows (σ := δ) K}
  {extra : List ReadAt} {order : Order}
  {alloc : Nat → Option (List (DriverIndexedClash.Cell (Kept σ)))}

abbrev args := argv true paths
abbrev config (settings : LinkReference.Command.State → BaldStage.Settings) :=
  settings (DriverStripParity.state true paths)

open bald_input_parse ParseReturns in

/-- Produce the batch and slice required below without assuming the
result of either parser, the COMDAT pass, or any binding call. -/
theorem prepared [Quiet σ] [QuietTables σ] [QuietClasses σ]
    (r : DriverReadJoin.Reader σ (Kept σ)) (laws : DriverReadJoin.Contracts r)
    (settings : LinkReference.Command.State → BaldStage.Settings) (i : BaldStage.Inner) :
    ∃ raw, ∃ us : Slice (DriverBindTables.Object σ),
      DriverReadJoin.Batch r (DriverReadJoin.command settings) (inner i) files
        (config settings) paths raw ∧ us.val = raw.map Raw.object ∧
      ∀ n < paths.length, Offer (raw.map Raw.object) (decoded raw) (walk us) [102] n 1 ∧
        ¬ Offer (raw.map Raw.object) (decoded raw) (walk us) [103] n 1 := by
  obtain ⟨raw,read⟩ := DriverReadJoin.batch r (DriverReadJoin.command settings) (inner i)
    laws eligible (config settings)
  have fits : (raw.map Raw.object).length ≤ Std.Usize.max := by
    have := (DriverBindTables.batch laws domain read).few
    scalar_tac
  let us := Slice.from (raw.map Raw.object) fits
  have val : us.val = raw.map Raw.object := Slice.from_val _ _
  exact ⟨raw,us,read,val,fun n lt =>
    ⟨((occurrence laws read val n lt).1 _).mpr rfl,altered laws read val n lt⟩⟩

theorem refused (b : Bindings (DriverIndexedClash.Stage (inner i) (Kept σ)) ρ)
    (tail : Calls ((inner i).types (Kept σ))) (frontEnd : b.c = DriverBindTables.calls r settings i tail)
    (laws : DriverReadJoin.Contracts r)
    (read : DriverReadJoin.Batch r (DriverReadJoin.command settings) (inner i) files
      (config settings) paths raw) (val : us.val = raw.map Raw.object)
    (hash : KeysOf (σ := σ) r.storage keys)
    (occ : DriverBindNumbering.Occurrences) (estimates : Std.Array Std.Usize 16#usize)
    (ahead : Nat → Bool) (enabled : Bool) (p : Setup (Kept σ) τ ρ)
    (same : strict p.inputs = walk us)
    (pass : DriverProductionNames.check keys (raw.map Raw.object) extra = true)
    (aligned : Aligned occ (raw.map Raw.object) (decoded raw) (strict p.inputs)
      (region p.storage ((lookOf keys).route [102]) p.exclude 0#u32) keyOf source)
    (ready : DriverNumberedOrigins.Ready
      ⟨r.storage,across BaldStage.Parsed.file us,occ,estimates,ahead⟩ (raw.map Raw.object)
      (region p.storage ((lookOf keys).route [102]) p.exclude 0#u32) order alloc)
    (dispatch : ∀ z, b.calls.globals (config settings) (raw.map Raw.object) = some z →
      Dispatch p (b.collected (b.calls.winners (config settings) (raw.map Raw.object)
        (walk us).discarded z)) ((lookOf keys).route [102])
        ⟨r.storage,across BaldStage.Parsed.file us,occ,estimates,ahead⟩ order enabled alloc) :
    let x := config settings
    let objs := raw.map Raw.object
    let d := (walk us).discarded
    Ideal.binding b.calls files args = none ∧ (driven b.calls).link files args = none ∧
    ∀ z, b.calls.globals x objs = some z →
      let w := b.calls.winners x objs d z
      Reached b files args x raw objs d w ∧ b.calls.bind x objs d w = none ∧
      Trace b x raw d w p ⟨r.storage,across BaldStage.Parsed.file us,occ,estimates,ahead⟩
        order enabled alloc keys [102] 0 1 1 1 := by
  intro x objs d
  have command := DriverReadJoin.interpreted settings domain
  have tables : DriverBindTables.Pass us :=
    DriverBindTables.passOf (by rw [val]; exact DriverBindTables.batch laws domain read)
  have comdat : b.calls.comdat x objs = some d := by
    change b.c.comdat _ _ = _
    rw [frontEnd]
    change DriverBindTables.masks (raw.map Raw.object) = some d
    rw [← val]; exact tables.comdat
  have offers (n : Nat) (lt : n < paths.length) :
      Offer objs (decoded raw) (strict p.inputs) [102] n 1 := by
    rw [same]
    obtain ⟨_,_,_,_,ordered⟩ := selectedAt n lt
    exact selectedOffer laws read val (nm := "f") (j := 1) ordered List.mem_cons_self
  cases h : b.calls.globals x objs with
  | some z =>
    obtain ⟨reached_,stop,fail,link,traced⟩ := DriverIndexedClash.refused b (install i tail)
      frontEnd command read comdat h (small read) laws.layouts hash (across BaldStage.Parsed.file us)
      (by simp [across,val]) occ estimates ahead enabled p pass aligned ready
      (offers 0 (by decide)) (offers 1 (by decide)) (by decide) (dispatch z h)
    refine ⟨fail,link,?_⟩
    intro z' eq
    cases Option.some.inj eq
    exact ⟨reached_,stop,traced⟩
  | none =>
    have start : Ideal.command b.calls files args = some (x,raw) := by
      change b.c.openInputs _ _ = _
      rw [frontEnd]
      let fr := DriverProductionRoot.Bald.front (inner i)
        (DriverReadJoin.source r (DriverReadJoin.command settings))
      have first : fr.command files args = some (x,paths) := command
      rw [DriverBindTables.calls,DriverProductionRoot.Bald.production,
        DriverProductionRoot.opened fr _ first,read.run]; rfl
    have objects : Ideal.objects b.calls files args = some objs := by
      simp only [Ideal.objects,Ideal.raw,start,Option.bind_eq_bind]
      change (b.c.select files x raw >>= fun us => us.mapM b.c.parse) = _
      rw [frontEnd]
      exact DriverProductionRoot.materialized _ (install i tail) raw
    have failed : Ideal.binding b.calls files args = none := by
      simp only [Ideal.binding,Ideal.winners,Ideal.dropped,Ideal.shards,start,objects,
        Option.bind_eq_bind,Option.bind,comdat,h]
    refine ⟨failed,?_,by simp⟩
    rw [driven_link]
    apply link_none_inputs
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro v ok
    have ran := (known ok).2.2.1
    rw [failed] at ran
    cases ran

#print axioms prepared
#print axioms refused
end LinkReference.Equivalence.DriverClashOffers
