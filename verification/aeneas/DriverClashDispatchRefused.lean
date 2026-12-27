import DriverClashDispatch

/-! Compute the collection of the returned winner. Only the argument
projection at that winner is used. Both offers, placement of the conflict
and the bind slot refer to one eager batch. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverClashDispatch
open DriverIndexedClash
open LinkRoutes DriverProductionDuplicate DriverClashJoin DriverBindOrigins
open DriverNumberedOrigins DriverProductionNames
open DriverProductionRoot (Raw)
open DriverGnuDomain (argv inv)
open bald_input_parse (Layouts KeysOf lookOf)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {ω τ ρ σ υ δ K : Type} [bald_resolve_walk.Foreign ω] [reporter_walk.Foreign τ]
  [reporter_walk.Calls τ] [bald_resolve_shard_state.Foreign ρ]
  [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ] [bald_output_apply_types.Foreign υ]
  [bald_resolve_shards.Foreign δ] {i : BaldStage.Inner}
  {r : DriverReadJoin.Reader σ υ} {cmd : DriverReadJoin.Command}
  {fs : CoreLink.Files} {paths : List String} {strip : Bool} {x : BaldStage.Settings}
  {raw : List (Raw (BaldStage.Parsed υ))} {keys : Keys}
  {keyOf : KeyFn K} {source : Nat → bald_resolve_shards.FileRows (σ := δ) K}
  {extra : List ReadAt} {order : Order} {enabled : Bool}
  {alloc : Nat → Option (List (DriverIndexedClash.Cell ω))}

theorem refused (b : Bindings (DriverIndexedClash.Stage i υ) ρ)
    (tail : Calls (i.types υ)) (frontEnd : b.c = DriverProductionRoot.Bald.production
      (DriverReadJoin.source r cmd) tail)
    (command : cmd inv fs (argv strip paths) = some (x,paths))
    (batch : DriverReadJoin.Batch r cmd i fs x paths raw)
    {d : i.Dropped} {z : i.Shards}
    (comdat : b.calls.comdat x (raw.map Raw.object) = some d)
    (globals : b.calls.globals x (raw.map Raw.object) = some z)
    (small : ∀ item ∈ raw, item.bytes.size < 2^32)
    (layouts : Layouts σ) (hash : KeysOf (σ := σ) r.storage keys)
    (files : Slice (bald_output_apply_types.bald_input_types.ObjectFile (σ := υ)))
    (ordered : files.val = (raw.map Raw.object).map BaldStage.Parsed.file)
    (occ : DriverBindNumbering.Occurrences) (estimates : Std.Array Std.Usize 16#usize)
    (ahead : Nat → Bool) (enabled : Bool) (c : Captures ω τ ρ)
    (pass : DriverProductionNames.check keys (raw.map Raw.object) extra = true)
    {text f j g k}
    (aligned : Aligned occ (raw.map Raw.object) (decoded raw) (strict c.inputs)
      (region c.storage ((lookOf keys).route text) c.exclude 0#u32) keyOf source)
    (ready : DriverNumberedOrigins.Ready ⟨r.storage,files,occ,estimates,ahead⟩ (raw.map Raw.object)
      (region c.storage ((lookOf keys).route text) c.exclude 0#u32) order alloc)
    (left : Offer (raw.map Raw.object) (decoded raw) (strict c.inputs) text f j)
    (right : Offer (raw.map Raw.object) (decoded raw) (strict c.inputs) text g k)
    (different : (f,j) ≠ (g,k))
    (args : i.Winners → Inputs ω τ ρ (bald_input_parse.bald_input_storage.LinkStorage (σ := σ))
      (bald_output_apply_types.bald_input_types.ObjectFile (σ := υ)))
    (atWinner : args (b.calls.winners x (raw.map Raw.object) d z) =
      ⟨⟨r.storage,files,occ,estimates,ahead⟩,order,enabled,alloc,c⟩)
    (guards : ∀ rs, (Scan.run ⟨r.storage,files,occ,estimates,ahead⟩) = some rs →
      ∀ ns : Slice DriverBindRegions.Row, ns.val = rows order rs →
      ∀ t, DriverBindRegions.resolveMid ns [] enabled alloc = some t →
        Guards (H := bald_input_parse.bald_input_storage.LinkStorage (σ := σ))
          ⟨⟨r.storage,files,occ,estimates,ahead⟩,order,enabled,alloc,c⟩
          ((lookOf keys).route text) ns t) :
    let us := raw.map Raw.object
    let w := b.calls.winners x us d z
    let linked := binder b args
    let a := linked.collected w
    output (args w) = some a.v ∧ a.v.val.length = 16 ∧ a.rows.length = 16 ∧
    Dispatch (setup c) a ((lookOf keys).route text) ⟨r.storage,files,occ,estimates,ahead⟩
      order enabled alloc ∧
    (∀ rs, (args w).scan.run = some rs → ∀ ns : Slice DriverBindRegions.Row,
      ns.val = rows order rs → ∀ t, DriverBindRegions.resolveMid ns [] enabled alloc = some t →
      ∀ index < 16, At c ns t a index) ∧
    DriverIndexedClash.Reached linked fs (argv strip paths) x raw us d w ∧
    linked.calls.bind x us d w = none ∧ Ideal.binding linked.calls fs (argv strip paths) = none ∧
    (driven linked.calls).link fs (argv strip paths) = none ∧
    DriverIndexedClash.Trace linked x raw d w (setup c)
      ⟨r.storage,files,occ,estimates,ahead⟩ order enabled alloc keys text f j g k := by
  intro us w linked a
  let packet : Inputs ω τ ρ (bald_input_parse.bald_input_storage.LinkStorage (σ := σ))
      (bald_output_apply_types.bald_input_types.ObjectFile (σ := υ)) :=
    ⟨⟨r.storage,files,occ,estimates,ahead⟩,order,enabled,alloc,c⟩
  have eq : args w = packet := atWinner
  have result : a = attach packet (b.collected w) := congrArg (fun y => attach y (b.collected w)) eq
  obtain ⟨rs,ns,t,_,_,_,_,_,_,_,_,run,_,_,_,_,_,_,same,mid,_⟩ :=
    DriverNumberedOrigins.batch_twice batch small layouts hash files ordered occ estimates ahead
      enabled c.exclude c.inputs c.storage pass aligned ready left right different
  obtain ⟨out,_,count,_,jobs⟩ :=
    dispatch (x := packet) run same mid (guards rs run ns same t mid) (b.collected w)
  rw [← result] at out count jobs
  have length : a.rows.length = 16 := by rw [Collection.rows,Drain.count,count]
  refine ⟨eq.symm ▸ out,count,length,jobs,?_,?_⟩
  · intro rs' run' ns' same' t' mid'
    rw [eq] at run'
    have part := partition (guards rs' run' ns' same' t' mid').fresh mid'
    have size : ns'.val.length = 16 := by
      rw [same']; simp [rows,DriverBindRegions.number,Scan.length run']
    exact (allRows part size (jobs rs' run' ns' same' t' mid')).2
  · exact DriverIndexedClash.refused linked tail frontEnd command batch comdat globals small
      layouts hash files ordered occ estimates ahead enabled (setup c) pass aligned ready
      left right different jobs

#print axioms refused
end LinkReference.Equivalence.DriverClashDispatch
