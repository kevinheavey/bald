import DriverNumberedOriginsBatch
import DriverNumberedOriginsCursor

/-! Direct adapter for the unrestricted cursor in BindOrigins.batch_twice.
That interface requires a valid FileRows entry on *any* successful
identity, even for the stale cursor retained by an ineligible enter.
Use it when every file activates the chosen shard. The general batch
theorem uses only the guarded domain and the final visibility law. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence DriverBindOrigins DriverProductionNames DriverProductionDuplicate
open DriverBindNumbering
open bald_input_parse (Layouts KeysOf lookOf)
open DriverProductionRoot (Raw)
open bald_resolve_names (Spot)
open private DriverBindNumbering.entered from DriverBindNumberingCalls
namespace DriverNumberedOrigins
set_option maxHeartbeats 1800000
variable {σ τ ω ρ K H A G : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]
  [bald_output_apply_types.Foreign τ] [bald_resolve_walk.Foreign ω] [bald_resolve_shards.Foreign ρ]
  {us : List (BaldStage.Parsed τ)} {infos : Nat → Relr.Elf.Objects.FileInfo}
  {inputs : bald_resolve_walk.Inputs (σ := ω)} {d : Region ω}
  {keyOf : KeyFn K} {source : Nat → bald_resolve_shards.FileRows (σ := ρ) K}
  {c : Scan H A} {s : Nat}

def Entered (c : Scan H A) (s : Nat) (w : Walk) (f : Nat) : Prop :=
  w.visit = f ∧ ∃ u, ∃ j : Std.Usize, ∃ range, j.val = f ∧
    methods.enter (view (c.seed s) u) j = ok (range,view (c.seed s) w)

/-- Replay the recorded writes on an occurrence image. Only successful
stores change its projection. Replaying already-visible stores leaves
the published array unchanged. This is a physical storage contract,
separate from the catalog's unit-valued store. -/
structure Snapshots (c : Scan H A) (s : Nat) (d : Region ω) (count : Nat) where
  image : (Spot → Option Nat) → Nat → List bald_resolve_walk.bald_resolve_occ.Occ
  write : ∀ w f, Entered c s w f → ∀ a l v, methods.number (view (c.seed s) w) a l = ok v →
    d.stored (image (Function.update w.got (f,a.val) (some l.val))) =
      Function.update (d.stored (image w.got)) (f,a.val) (some l.val)
  replay : ∀ w, Published d count w → image w.got = d.entries

def Active (c : Scan H A) (s count : Nat) :=
  ∀ f < count, ∃ mask, c.occ.unkeyed.val[f]? = some mask ∧ mask.val.testBit s = true

/-- Construct the old input record, including its exact run field,
from the selected observed call. -/
def numbering (files : Files us infos inputs d keyOf source) (storage : Storage c.occ us d keyOf source)
    (hs : s < 16) (same : d.shard = index s) (count : c.files.len.val = us.length)
    (on_ : Active c s us.length) (mem : Snapshots c s d us.length)
    (few : ∀ xs : List bald_resolve_names.Name, xs.Nodup →
      (∀ x ∈ xs, ∃ p ∈ bald_resolve_names.spots d.span us.length, identityAt us (d.index us) p = some x) →
        xs.length < 2^32)
    {cap n w t} (call : c.call s cap = ok (n,w,t)) (pub : Published d us.length w) :
    Numbering us d keyOf source where
  S := Walk
  N := Shard H
  sym := full (c.seed s)
  num := shardNames
  storage v := mem.image v.got
  inside := Entered c s
  table := DriverBindNumbering.lookup
  files := c.files.len
  count := count
  keyed := 0#u32
  added := n
  start := initial
  finish := w
  initial := with_capacity_in cap c.storage
  final := t
  view := view (c.seed s)
  enter := by
    intro u f range v ran
    have step := DriverBindNumbering.entered (seed := c.seed s) (w := u) (w' := v) (f := f) (r := range) ran
    obtain ⟨visit,_,cases_⟩ := eligibility (p := c.phase) (ahead := c.ahead s) hs
      (w := u) (w' := v) (f := f) (r := range) ran
    have hf : f.val < us.length := by
      rcases cases_ with ⟨_,get,_⟩ | ⟨_,_,_,_,get,_⟩
      · exact (List.getElem?_eq_some_iff.mp get).1.trans_eq storage.masks
      · exact (List.getElem?_eq_some_iff.mp get).1.trans_eq storage.count
    obtain ⟨_,_,_,_,_,_,_,_,_,pre,_,post,_⟩ := storage.file f.val hf
    have writes : v.got = u.got := by
      change (callbacks (c.seed s)).enter u f = _ at ran
      simp only [callbacks] at ran
      obtain ⟨⟨_,_⟩,_,last⟩ := PartialLoop.bound ran
      simp only [uncurry,ok.injEq,Prod.mk.injEq] at last
      obtain ⟨rfl,rfl⟩ := last
      rfl
    refine ⟨step,same.symm,?_,?_,by rw [writes],visit,u,f,range,rfl,step⟩
    · change (c.occ.per_file.val[f.val]?).map _ = _
      rw [pre,post]; rfl
    · intro mask get off
      obtain ⟨_,at_,bit⟩ := on_ f.val hf
      cases Option.some.inj (at_.symm.trans get)
      rw [same,shard_index hs,bit] at off
      contradiction
  identity := fun _ => rfl
  entry := by
    rintro v f a o ⟨_,u,j,range,rfl,step⟩ read
    have hf : j.val < us.length := by
      have test := bald_resolve_shards.enter_reads (s := view (c.seed s) u)
        (f := j) (s' := view (c.seed s) v) (r := range) ((shard_index hs).trans_lt hs) step
      rcases test with ⟨_,get,_⟩ | ⟨_,_,_,_,get,_⟩
      · exact (List.getElem?_eq_some_iff.mp get).1.trans_eq storage.masks
      · exact (List.getElem?_eq_some_iff.mp get).1.trans_eq storage.count
    obtain ⟨mask,get,bit⟩ := on_ j.val hf
    exact prepared_entry (phase := c.phase) (ahead := c.ahead s) files storage hs same
      (w := u) (v := view (c.seed s) v) (r := range) (a := a) (o := o) (f := j) get bit step read
  number := by
    intro v f a l z inside ran
    change (callbacks (c.seed s)).number v a l = _ at ran
    simp only [callbacks] at ran
    obtain ⟨y,step,last⟩ := PartialLoop.bound ran
    cases ok_injective last
    rw [same_cursor step] at step
    refine ⟨step,inside,?_⟩
    change d.stored (mem.image (Function.update v.got (v.visit,a.val) (some l.val))) = _
    rw [inside.1]
    exact mem.write v f inside a l _ step
  finds := finds
  room := by
    simp only [count,show (0#u32 : Std.U32).val = 0 by rfl,Nat.zero_add]
    exact few
  empty := fun _ => rfl
  ran := unguard call
  published := mem.replay w pub


variable {r : DriverReadJoin.Reader σ τ} {keys : Keys}
  {extra : List ReadAt} {order : Order} {alloc : Nat → Option (List G)}

/-- Directly apply the original batch_twice to the same indexed return
and base, when the stronger callback and snapshot laws are available.
Its lookup result concerns exactly the table projected into the split. -/
theorem active_batch {cmd i disk x paths raw} (batch : DriverReadJoin.Batch r cmd i disk x paths raw)
    (small : ∀ item ∈ raw, item.bytes.size < 2^32)
    (layouts : Layouts σ) (hash : KeysOf (σ := σ) r.storage keys)
    (files : Slice (bald_output_apply_types.bald_input_types.ObjectFile (σ := τ)))
    (ordered : files.val = (raw.map Raw.object).map BaldStage.Parsed.file)
    (occ : DriverBindNumbering.Occurrences) (estimates : Std.Array Std.Usize 16#usize)
    (ahead : Nat → Bool) (enabled exclude : Bool)
    (inputs : bald_resolve_walk.Inputs (σ := ω))
    (storage : bald_resolve_walk.region.Names (σ := ω))
    (pass : DriverProductionNames.check keys (raw.map Raw.object) extra = true)
    {text f j g k}
    (aligned : Aligned occ (raw.map Raw.object) (decoded raw) (strict inputs)
      (region storage ((lookOf keys).route text) exclude 0#u32) keyOf source)
    (ready : Ready ⟨r.storage,files,occ,estimates,ahead⟩ (raw.map Raw.object)
      (region storage ((lookOf keys).route text) exclude 0#u32) order alloc)
    (left : Offer (raw.map Raw.object) (decoded raw) (strict inputs) text f j)
    (right : Offer (raw.map Raw.object) (decoded raw) (strict inputs) text g k)
    (different : (f,j) ≠ (g,k))
    (active : Active (Scan.mk r.storage files occ estimates ahead) ((lookOf keys).route text) raw.length)
    (snaps : Snapshots (Scan.mk r.storage files occ estimates ahead) ((lookOf keys).route text)
      (region storage ((lookOf keys).route text) exclude 0#u32) raw.length) :
    let c := Scan.mk r.storage files occ estimates ahead
    let i := (lookOf keys).route text
    let us := raw.map Raw.object
    ∃ rs n table w trace b q id,
      let d := region storage i exclude b
      c.run = some rs ∧ rs[i]? = some ((0#u32,n,table),w) ∧
      (∃ ns : Slice DriverBindRegions.Row, ∃ buf, ns.val = rows order rs ∧
        DriverBindRegions.resolveMid ns [] enabled alloc = some trace ∧
        DriverBindRegions.Bound ns buf enabled [] trace ∧ b.val = LinkReference.Keys.before ns.val i ∧
        AtSlot trace buf i d (query keys q) id) ∧
      spelling q = text ∧ DriverBindNumbering.lookup table (query keys q) = some id ∧
      Located us (strict inputs) d.walk id f j ∧ Located us (strict inputs) d.walk id g k ∧
      d.Writes f j id ∧ d.Writes g k id ∧
      2 ≤ (strongRows (strict inputs) d.walk id).length := by
  intro c i us
  have hs : i < 16 := routed keys text
  have idx := shard_index hs
  obtain ⟨rs,ns,trace,buf,cap,n,t',w',b,_,_,run,_,get,pos,call,_,_,equal,mid,bound,_,_,word,_⟩ :=
    batch_twice batch small layouts hash files ordered occ estimates ahead enabled exclude inputs
      storage pass aligned ready left right different
  let d := region storage i exclude b
  have st : Storage occ us d keyOf source := by
    obtain ⟨num,masks,zero,file⟩ := aligned.storage
    exact ⟨num,masks,zero,file⟩
  have a : Aligned occ us (decoded raw) (strict inputs) d keyOf source :=
    ⟨st,aligned.same,aligned.count,aligned.few,aligned.ordered,aligned.carried,aligned.first,aligned.metadata⟩
  have slots := ready.slots rs run
  change ∀ p ∈ bald_resolve_names.spots d.span us.length,
    (region storage i exclude (LinkReference.Keys.narrow
      (LinkReference.Keys.before (rows order rs) (index i).val))).Ready p at slots
  rw [idx,← equal,← word] at slots
  have narrow : LinkReference.Keys.narrow b.val = b :=
    UScalar.eq_of_val_eq (LinkReference.Keys.narrow_val b.bv.isLt)
  rw [narrow] at slots
  have ff := a.files (idx.trans_lt hs) slots
  have count : c.files.len.val = us.length := by simp [c,ordered,us]
  have len : us.length = raw.length := List.length_map _
  rw [← len] at active snaps
  have images : Snapshots c i d us.length := ⟨snaps.image,snaps.write,snaps.replay⟩
  have pub := ready.publish
  change ∀ cap n w t, estimates.val[(index i).val]? = some cap →
    c.call (index i).val cap = ok (n,w,t) → Published d us.length w at pub
  rw [idx] at pub
  let model := numbering (c := c) ff st hs rfl count active images ready.few call (pub _ _ _ _ get call)
  obtain ⟨q,id,spelling_,found,l,r_,lw,rw_,_,_,two⟩ :=
    DriverBindOrigins.batch_twice batch small layouts hash ff model pass idx.symm left right different
  have at_ : ns.val[i]? = some (project order i ((0#u32,n,t'),w')) := by
    rw [equal]; exact indexed pos
  have read : Reads (c.seed i) d.span (identityAt us (d.index us)) :=
    DriverNumberedOrigins.reads (phase := c.phase) (ahead := ahead i) ff st hs rfl
  have size : Room (c.seed i) c.files.len := by
    apply room_of_reads read
    rw [count]; exact ready.few
  have graph := support (canonical _) size call
  obtain ⟨local_,entries⟩ := projected (n := n) (t := t') graph order i w'
  have base : d.base = LinkReference.Keys.narrow (LinkReference.Keys.before ns.val i) := by
    rw [← word,narrow]; rfl
  exact ⟨rs,n,t',w',trace,b,q,id,run,pos,⟨ns,buf,equal,mid,bound,word,
    slot bound at_ local_ base ((entries (query keys q) id).mp found)⟩,
    spelling_,found,l,r_,lw,rw_,two⟩

#print axioms numbering
#print axioms active_batch
end DriverNumberedOrigins
