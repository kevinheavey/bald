import DriverIndexedClashDriver

/-! From ordered stamped objects to the strict GNU invocation. The serial
collection is a caller effect at the computed split. Its worker, table,
two visits and delivery refer to one index and one winner. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverIndexedClash
open LinkRoutes DriverProductionDuplicate DriverClashJoin DriverBindOrigins
open DriverNumberedOrigins DriverProductionNames
open DriverProductionRoot (Raw)
open DriverGnuDomain (argv inv)
open bald_input_parse (Layouts KeysOf lookOf)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {ω τ ρ σ υ δ K H A : Type} [bald_resolve_walk.Foreign ω] [reporter_walk.Foreign τ]
  [reporter_walk.Calls τ] [bald_resolve_shard_state.Foreign ρ]
  [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ] [bald_output_apply_types.Foreign υ]
  [bald_resolve_shards.Foreign δ] {i : BaldStage.Inner}
  {r : DriverReadJoin.Reader σ υ} {cmd : DriverReadJoin.Command}
  {fs : CoreLink.Files} {paths : List String} {strip : Bool} {x : BaldStage.Settings}
  {raw : List (Raw (BaldStage.Parsed υ))} {keys : Keys}
  {keyOf : KeyFn K} {source : Nat → bald_resolve_shards.FileRows (σ := δ) K}
  {extra : List ReadAt} {order : Order} {enabled : Bool}
  {alloc : Nat → Option (List (Cell ω))}

/-- Only the reached number vector and successful split trigger the
worker contract. No request for the output of any individual walk. -/
def Dispatch (p : Setup ω τ ρ) (a : Collection ρ) (s : Nat)
    (c : Scan H A) (order : Order) (enabled : Bool) (alloc : Nat → Option (List (Cell ω))) :=
  ∀ rs, c.run = some rs → ∀ ns : Slice DriverBindRegions.Row, ns.val = rows order rs →
    ∀ t, DriverBindRegions.resolveMid ns [] enabled alloc = some t → Serial ns t p a s

/-- Evidence at the exact worker. Delivery retains the message offset,
successful push, suffix and final permutation if the check was reached. -/
def Trace (b : Bindings (Stage i υ) ρ) (x : BaldStage.Settings)
    (raw : List (Raw (BaldStage.Parsed υ))) (d : i.Dropped) (w : i.Winners)
    (p : Setup ω τ ρ) (c : Scan H A) (order : Order) (enabled : Bool)
    (alloc : Nat → Option (List (Cell ω))) (keys : Keys) (text : List Nat) (f j g k : Nat) : Prop :=
  let s := (lookOf keys).route text
  let us := raw.map Raw.object
  ∃ rs, ∃ ns : Slice DriverBindRegions.Row, ∃ t : DriverBindRegions.Trace (Cell ω),
    ∃ buf cap n table cursor q id, ∃ walk : DriverBindRegions.Walk (Cell ω),
    ∃ serial : Serial ns t p (b.collected w) s, ∃ few : p.inputs.files.val.length ≤ 2^32,
    ∃ hn : ns.val[s]? = some (project order s ((0#u32,n,table),cursor)),
    ∃ hw : t.calls[s]? = some walk,
    let worker := site serial few hn hw
    let item : Item ω := (s,((project order s ((0#u32,n,table),cursor),walk.globals),walk.sections))
    let localView := p.whereAt ns s
    c.run = some rs ∧ rs.length = 16 ∧ c.estimates.val[s]? = some cap ∧
    rs[s]? = some ((0#u32,n,table),cursor) ∧ c.call s cap = ok (n,cursor,table) ∧
    ns.val = rows order rs ∧ DriverBindRegions.resolveMid ns [] enabled alloc = some t ∧
    DriverBindRegions.Bound ns buf enabled [] t ∧
    t.calls.map DriverBindRegions.Walk.shard = List.range 16 ∧
    walk.shard = s ∧ walk.base = localView.base ∧
    localView.base.val = LinkReference.Keys.before ns.val s ∧
    spelling q = text ∧ DriverBindNumbering.lookup table (query keys q) = some id ∧
    AtSlot t buf s localView (query keys q) id ∧
    (p.frame item).receiver.shard.val = s ∧
    (p.frame item).state.cells.val = walk.globals ∧
    (p.frame item).sections.val = walk.sections ∧
    Located us worker.inputs worker.on id f j ∧ Located us worker.inputs worker.on id g k ∧
    localView.Writes f j id ∧ localView.Writes g k id ∧
    2 ≤ (strongRows worker.inputs worker.on id).length ∧
    (∀ (offers : DriverTwicePair.Rows) nm,
      (∀ a os, offers[a]? = some os → ∀ l,
        (⟨nm,l,.regular false⟩ : CoreLink.Offer SystemLink.Claim) ∈ os →
          Offer us (decoded raw) worker.inputs text a l) →
      Covers us worker.inputs worker.on id offers nm) ∧
    (∀ y, (b.collected w).rows[s]? = some y →
      y = { (p.frame item).rest with errors := y.errors }) ∧
    Delivery b worker x us d

theorem refused (b : Bindings (Stage i υ) ρ)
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
    (ahead : Nat → Bool) (enabled : Bool) (p : Setup ω τ ρ)
    (pass : DriverProductionNames.check keys (raw.map Raw.object) extra = true)
    {text f j g k}
    (aligned : Aligned occ (raw.map Raw.object) (decoded raw) (strict p.inputs)
      (region p.storage ((lookOf keys).route text) p.exclude 0#u32) keyOf source)
    (ready : DriverNumberedOrigins.Ready ⟨r.storage,files,occ,estimates,ahead⟩ (raw.map Raw.object)
      (region p.storage ((lookOf keys).route text) p.exclude 0#u32) order alloc)
    (left : Offer (raw.map Raw.object) (decoded raw) (strict p.inputs) text f j)
    (right : Offer (raw.map Raw.object) (decoded raw) (strict p.inputs) text g k)
    (different : (f,j) ≠ (g,k))
    (dispatch : Dispatch p (b.collected (b.calls.winners x (raw.map Raw.object) d z))
      ((lookOf keys).route text) ⟨r.storage,files,occ,estimates,ahead⟩ order enabled alloc) :
    let us := raw.map Raw.object
    let w := b.calls.winners x us d z
    Reached b fs (argv strip paths) x raw us d w ∧
    b.calls.bind x us d w = none ∧ Ideal.binding b.calls fs (argv strip paths) = none ∧
    (driven b.calls).link fs (argv strip paths) = none ∧
    Trace b x raw d w p ⟨r.storage,files,occ,estimates,ahead⟩ order enabled alloc keys text f j g k := by
  intro us w
  have h := reached b tail frontEnd command batch comdat globals
  let s := (lookOf keys).route text
  obtain ⟨rs,ns,t,buf,cap,n,table,cursor,word,q,id,run,len,get,pos,call,_,_,same,mid,bound,
    seq,_,prefix_,spell,hit,slot,l,rw_,lw,wr,_,_,two,all⟩ :=
    DriverNumberedOrigins.batch_twice batch small layouts hash files ordered occ estimates ahead
      enabled p.exclude p.inputs p.storage pass aligned ready left right different
  have hn : ns.val[s]? = some (project order s ((0#u32,n,table),cursor)) := by
    rw [same]; exact indexed pos
  have eq : word = base ns s := by
    unfold base
    rw [← prefix_]
    exact UScalar.eq_of_val_eq (LinkReference.Keys.narrow_val word.bv.isLt).symm
  subst word
  have saved := slot
  obtain ⟨walk,_,_,hw,sh,be,_⟩ := slot
  have serial := dispatch rs run ns same t mid
  have few : p.inputs.files.val.length ≤ 2^32 := aligned.count.trans_le aligned.few
  let worker := site serial few hn hw
  have pair : Pair b worker _root_.id us := by
    refine ⟨id,f,j,g,k,?_,?_,different⟩
    · change Located (us.map _root_.id) _ _ _ _ _
      rw [List.map_id]; exact l
    · change Located (us.map _root_.id) _ _ _ _ _
      rw [List.map_id]; exact rw_
  have stopped := (DriverClashJoin.bind_none (x := x) (d := d) b worker _root_.id pair).1
  obtain ⟨failed,link,delivery⟩ := DriverClashJoin.refused b worker _root_.id h.command h.objects h.dropped h.wins pair
  have frame := serial.selected _ (position hn hw)
  exact ⟨h,stopped,failed,link,rs,ns,t,buf,cap,n,table,cursor,q,id,walk,serial,few,hn,hw,
    run,len,get,pos,call,same,mid,bound,seq,sh,be,prefix_,spell,hit,saved,frame.shard,frame.cells,frame.space,
    l,rw_,lw,wr,two,all,fun _ => sameFrame worker,delivery⟩

#print axioms refused
end LinkReference.Equivalence.DriverIndexedClash
