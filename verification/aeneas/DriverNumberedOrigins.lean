import DriverNumberedOriginsSlot
import DriverNumberedOriginsRows

/-! From the raw ordered GNU batch to one indexed serial walk. Neither
the shard, reservation, output vector, table hits nor slot words are
inputs. The last memory edge (visibility of writes) is explicit. -/
open Aeneas Aeneas.Std Result
open LinkReference.Keys (narrow before narrow_val)
open LinkReference.Equivalence DriverBindOrigins DriverProductionNames DriverProductionDuplicate
open DriverBindNumbering (lookup methods view with_capacity_in shardNames shard_index)
open bald_input_parse (Layouts KeysOf lookOf)
open bald_resolve_walk (Inputs)
open bald_resolve_names (spots)
namespace DriverNumberedOrigins
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {σ τ ω ρ K H A G : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
  [bald_output_apply_types.Foreign τ] [bald_resolve_walk.Foreign ω] [bald_resolve_shards.Foreign ρ]
  {r : DriverReadJoin.Reader σ τ} {us : List (BaldStage.Parsed τ)}
  {infos : Nat → Relr.Elf.Objects.FileInfo} {keys : Keys}
  {keyOf : KeyFn K} {source : Nat → bald_resolve_shards.FileRows (σ := ρ) K}
  {extra : List ReadAt} {inputs : Inputs (σ := ω)} {s : Nat}
  {order : Order} {alloc : Nat → Option (List G)} {enabled : Bool}

theorem routed (keys : Keys) (text : List Nat) : (lookOf keys).route text < 16 := by
  unfold lookOf
  exact Nat.mod_lt _ (by decide : 0 < 16)

def region (storage : bald_resolve_walk.region.Names (σ := ω)) (s : Nat)
    (exclude : Bool) (base : Std.U32) : Region ω :=
  ⟨storage,DriverBindNumbering.index s,base,exclude⟩

/-- Guards at the two successful cuts. Expose allocation and slot access
only at the computed total and base. The guard on distinct names rules
out counter wrap before the post-call numbers_fit test. -/
structure Ready (c : Scan H A) (us : List (BaldStage.Parsed τ))
    (d : Region ω) (order : Order) (alloc : Nat → Option (List G)) : Prop where
  success : c.Successful
  fit : ∀ rs, c.run = some rs → Fits order alloc rs
  others : ∀ i < 16, i ≠ d.shard.val → Room (c.seed i) c.files.len
  few : ∀ xs : List bald_resolve_names.Name, xs.Nodup →
    (∀ x ∈ xs, ∃ p ∈ spots d.span us.length, identityAt us (d.index us) p = some x) → xs.length < 2^32
  slots : ∀ rs, c.run = some rs → ∀ p ∈ spots d.span us.length,
    ({d with base := narrow (before (rows order rs) d.shard.val)} : Region ω).Ready p
  publish : ∀ cap n w table, c.estimates.val[d.shard.val]? = some cap →
    c.call d.shard.val cap = ok (n,w,table) → Published d us.length w

/-- A reached region with the exact batch coordinates and all the
surviving regular offers of this spelling, for use in ShardRuns. -/
def Numbered (c : Scan H A) (order : Order) (alloc : Nat → Option (List G)) (enabled : Bool)
    (us : List (BaldStage.Parsed τ)) (infos : Nat → Relr.Elf.Objects.FileInfo)
    (inputs : Inputs (σ := ω)) (d : Region ω) (keys : Keys) (text : List Nat)
    (f j g k : Nat) : Prop :=
  let i := (lookOf keys).route text
  ∃ rs, ∃ ns : Slice DriverBindRegions.Row, ∃ trace buf cap n table w b q id,
    let actual := {d with base := b}
    c.run = some rs ∧ rs.length = 16 ∧ c.estimates.val[i]? = some cap ∧
    rs[i]? = some ((0#u32,n,table),w) ∧ c.call i cap = ok (n,w,table) ∧ n.val ≤ 2^28 ∧
    bald_resolve_names.number.number_names methods shardNames (c.seed i)
      (with_capacity_in cap c.storage) c.files.len 0#u32 = ok (n,view (c.seed i) w,table) ∧
    ns.val = rows order rs ∧ DriverBindRegions.resolveMid ns [] enabled alloc = some trace ∧
    DriverBindRegions.Bound ns buf enabled [] trace ∧
    trace.calls.map DriverBindRegions.Walk.shard = List.range 16 ∧
    actual.shard.val = i ∧ b.val = before ns.val i ∧ spelling q = text ∧
    DriverBindNumbering.lookup table (query keys q) = some id ∧ AtSlot trace buf i actual (query keys q) id ∧
    Located us inputs actual.walk id f j ∧ Located us inputs actual.walk id g k ∧
    actual.Writes f j id ∧ actual.Writes g k id ∧
    (f,j) ∈ strongRows inputs actual.walk id ∧ (g,k) ∈ strongRows inputs actual.walk id ∧
    2 ≤ (strongRows inputs actual.walk id).length ∧
    ∀ (offers : DriverTwicePair.Rows) nm,
      (∀ a os, offers[a]? = some os → ∀ l,
        (⟨nm,l,.regular false⟩ : CoreLink.Offer SystemLink.Claim) ∈ os → Offer us infos inputs text a l) →
      Covers us inputs actual.walk id offers nm

theorem twice {c : Scan H (bald_output_apply_types.bald_input_types.ObjectFile (σ := τ))}
    (given : Given r us infos) (layouts : Layouts σ) (hash : KeysOf (σ := σ) r.storage keys)
    (ordered : c.files.val = us.map BaldStage.Parsed.file)
    (pass : DriverProductionNames.check keys us extra = true)
    (enabled : Bool) {text f j g k} {d : Region ω}
    (route : d.shard = DriverBindNumbering.index ((lookOf keys).route text))
    (aligned : Aligned c.occ us infos inputs d keyOf source)
    (ready : Ready c us d order alloc)
    (left : Offer us infos inputs text f j) (right : Offer us infos inputs text g k)
    (different : (f,j) ≠ (g,k)) :
    Numbered c order alloc enabled us infos inputs d keys text f j g k := by
  let i := (lookOf keys).route text
  have hs : i < 16 := routed keys text
  have idx : d.shard.val = i := by rw [route]; exact shard_index hs
  obtain ⟨rs,run⟩ := Scan.collect ready.success
  obtain ⟨cap,n,table,w,est,hit,call,guard_,raw⟩ := Scan.child run hs
  let b := narrow (before (rows order rs) i)
  let actual := {d with base := b}
  have same : actual.shard.val = i := idx
  have storage : Storage c.phase.toOccurrences us actual keyOf source := by
    obtain ⟨count,masks,zero,file⟩ := aligned.storage
    exact ⟨count,masks,zero,file⟩
  have files : Files us infos inputs actual keyOf source := by
    have a : Aligned c.occ us infos inputs actual keyOf source :=
      ⟨storage,aligned.same,aligned.count,aligned.few,aligned.ordered,aligned.carried,aligned.first,aligned.metadata⟩
    apply a.files (same.trans_lt hs)
    intro p mem
    have slot_ := ready.slots rs run p mem
    rw [idx] at slot_
    exact slot_
  have read : DriverBindNumbering.Reads (c.seed i) actual.span (identityAt us (actual.index us)) :=
    DriverNumberedOrigins.reads (phase := c.phase) (ahead := c.ahead i) files storage hs route
  have count : c.files.len.val = us.length := by simp [ordered]
  have room : ∀ z < 16, Room (c.seed z) c.files.len := by
    intro z lt
    by_cases eq : z = i
    · subst z
      apply room_of_reads read
      rw [count]
      exact ready.few
    · exact ready.others z lt (by rwa [idx])
  obtain ⟨ns,trace,buf,equal,mid,bound,sequence,each⟩ := regions run room enabled (ready.fit rs run)
  have at_ : ns.val[i]? = some (project order i ((0#u32,n,table),w)) := by
    rw [equal]; exact indexed hit
  have base : actual.base = narrow (before ns.val i) := by rw [equal]
  obtain ⟨walk,_,_,_,start,_⟩ := bound.region at_
  have word : b.val = before ns.val i := by
    change actual.base.val = _
    have small : walk.base.val < 2^32 := walk.base.bv.isLt
    rw [base,← start,narrow_val small]
  obtain ⟨q,mem,sp,short⟩ := asked given layouts hash files left
  have ans := numbered_lookup layouts hash (parsed given) (DriverBindNumbering.listed read)
    DriverBindNumbering.finds (by
      simp only [count,show (0#u32 : Std.U32).val = 0 by rfl,Nat.zero_add]
      exact ready.few) (fun _ => rfl) call pass (List.mem_append_left _ mem) short
  rw [count] at ans
  have pub := ready.publish
  rw [idx] at pub
  obtain ⟨id,found,rest⟩ := both given layouts hash files same.symm sp
    (visible (d := actual) (pub cap n w table est call) ans) left right different
  obtain ⟨local_,entries⟩ := each i _ hit
  exact ⟨rs,ns,trace,buf,cap,n,table,w,b,q,id,run,Scan.length run,est,hit,call,guard_,raw,equal,mid,
    bound,sequence,same,word,sp,found,slot bound at_ local_ base ((entries _ _).mp found),rest⟩

#print axioms routed
#print axioms twice
end DriverNumberedOrigins
