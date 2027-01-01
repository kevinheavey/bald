import DriverBindNumberingWalk
import DriverBindOrigins

/-! Identify the slice seen by the serial numbering callback with the
corresponding portion of the file's actual scatter. A successful scatter
also gives the mask bit for every nonempty keyless slice. After numbering
only offsets and symbol indices have to agree here. The local number
written to the atomic word is a separate publication obligation. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence.DriverBindOrigins
open DriverBindNumbering
open DriverProductionNames (identityAt)
open bald_resolve_shards (FileRows ShardSymbols rowOf shared)
open bald_resolve_shards.ShardSymbols.Insts.Bald_resolve_namesNumberSymbols (identity enter)
open bald_resolve_names (base before)

namespace DriverNumberedOrigins

variable {ω τ ρ K : Type} [bald_resolve_walk.Foreign ω] [bald_output_apply_types.Foreign τ]
  [bald_resolve_shards.Foreign ρ]

/-- The input arrays of the numbering closure are the scattered occurrences
and masks, in file order. The other catalog's post-store array has the
same offsets and symbol numbers. -/
structure Storage (occ : Occurrences) (us : List (BaldStage.Parsed τ))
    (d : Region ω) (keyOf : KeyFn K) (rows : Nat → FileRows (σ := ρ) K) : Prop where
  count : occ.per_file.val.length = us.length
  masks : occ.unkeyed.val.length = us.length
  keyless : ∀ f < us.length, ∀ (i : Std.Usize) m k, (rows f).metas.val[i.val]? = some m →
    keyOf.call (rows f).key_of (some i,(m.h,m.c,UScalar.cast .Usize m.len)) = ok k → k = 0#u32
  file : ∀ f < us.length, ∃ bounds : Boundaries, ∃ origin old slots out os xs,
    FileRanges ((rows f).metas.val.map (·.h.val % 16)) bounds origin ∧
    bald_resolve_names.scatter.scatter (shared keyOf) (rows f) (rows f).metas.len bounds.1 old slots = ok out ∧
    occ.per_file.val[f]? = some (xs,bounds) ∧ occ.unkeyed.val[f]? = some out.1 ∧
    d.names.per_file.val[f]? = some (os,bounds) ∧
    (Within ((rows f).metas.val.map (·.h.val % 16)) origin fun k => xs.val[k]? = out.2.2.1.val[k]?) ∧
    Within ((rows f).metas.val.map (·.h.val % 16)) origin fun k =>
      (os.val[k]?).map (·.sym) = (out.2.2.1.val[k]?).map (·.sym)

variable {us : List (BaldStage.Parsed τ)} {d : Region ω} {keyOf : KeyFn K}
  {rows : Nat → FileRows (σ := ρ) K} {infos : Nat → Relr.Elf.Objects.FileInfo}
  {inputs : bald_resolve_walk.Inputs (σ := ω)} {occ : Occurrences}

/-- The stamped-object bridge uses the same scatter as the numbering
closure. No second successful scatter or offset correspondence is needed. -/
theorem Storage.scattered (storage : Storage occ us d keyOf rows)
    {f : Nat} {u : BaldStage.Parsed τ} (file : us[f]? = some u)
    (first : (rows f).first = u.file.first_global)
    (metadata : (rows f).metas.val = u.file.gsym_meta.val.map convertMeta)
    (few : (rows f).first.val + (rows f).metas.val.length < 2^32)
    (lens : ∀ m ∈ (rows f).metas.val, m.len.val < 2147483647) :
    Scatter keyOf d f u (rows f) := by
  obtain ⟨bounds,origin,old,slots,out,os,_,parts,ran,_,_,post,_,copy⟩ :=
    storage.file f (List.getElem?_eq_some_iff.mp file).1
  exact ⟨first,metadata,few,lens,bounds,origin,old,slots,out,os,parts,ran,post,copy⟩

/-- Invert the placement of a symbol given its position in a shard. -/
private theorem offset {l : List Nat} {s j : Nat} (lt : j < base l (s+1) - base l s) :
    ∃ i, l[i]? = some s ∧ before l s i = j := by
  have eq := bald_resolve_names.listed (l := l) (row := id) (f := fun i => base l s + before l s i)
    s (fun _ _ => rfl)
  have mem : base l s + j ∈ (List.range' (base l s) (base l (s+1) - base l s)).map id :=
    List.mem_map.mpr ⟨_, List.mem_range'_1.mpr (by omega), rfl⟩
  rw [eq] at mem
  obtain ⟨i,mem,idx⟩ := List.mem_map.mp mem
  exact ⟨i,beq_iff_eq.mp (List.mem_filter.mp mem).2,Nat.add_left_cancel idx⟩

/-- Retain the successful FileRows.next callback when applying the
catalog's general scatter theorem. -/
private theorem witnessed (keys : KeyFn K) (r : FileRows (σ := ρ) K)
    (few : r.first.val + r.metas.val.length < 2^32)
    (lens : ∀ m ∈ r.metas.val, m.len.val < 2147483647) :
    bald_resolve_names.Scattered (shared keys) (r.metas.val.map (·.h.val % 16))
      (fun i => (rowOf keys r i).entry) (fun i => (rowOf keys r i).slot)
      (fun i => (∃ m, r.metas.val[i]? = some m ∧ bald_resolve_shards.Tells m (r.first.val + i) (rowOf keys r i)) ∧
        ∃ a : Std.Usize, a.val = i ∧ (shared keys).next r a = ok (rowOf keys r i,r))
      (· = r) := by
  have law := bald_resolve_shards.file_rows (keys := keys) r few lens
  refine ⟨law.counted,?_⟩
  intro r₀ a x r' inv call
  obtain ⟨place,entry,slot,good,last⟩ := law.next inv call
  subst r₀
  subst r'
  have back : (⟨BitVec.ofNat _ a.val⟩ : Std.Usize) = a :=
    UScalar.eq_of_val_eq (by change (BitVec.ofNat _ a.bv.toNat).toNat = _; simp)
  have row : rowOf keys r a.val = x := by simp only [rowOf,back,call]; rfl
  exact ⟨place,entry,slot,⟨good,a,rfl,by rw [row,call]⟩,rfl⟩

/-- Only the key callback needs the keyless hypothesis. A successful
FileRows.next then goes through the original, unkeyed keyed_row arm. -/
private theorem slot_zero {keys : KeyFn K} {r : FileRows (σ := ρ) K}
    {i : Std.Usize} {w r'}
    (keyless : ∀ (i : Std.Usize) m k, r.metas.val[i.val]? = some m →
      keys.call r.key_of (some i,(m.h,m.c,UScalar.cast .Usize m.len)) = ok k → k = 0#u32)
    (call : (shared keys).next r i = ok (w,r')) : w.slot = 0#u32 := by
  obtain ⟨⟨x,_⟩,run,last⟩ := PartialLoop.bound call
  cases ok_injective last
  unfold bald_resolve_shards.FileRows.Insts.Bald_resolve_namesScatterRowsOcc.next at run
  obtain ⟨m,read,run⟩ := PartialLoop.bound run
  obtain ⟨_,cast,run⟩ := PartialLoop.bound run
  obtain ⟨k,key,run⟩ := PartialLoop.bound run
  obtain ⟨_,row,last⟩ := PartialLoop.bound run
  cases ok_injective last
  have got : r.metas.val[i.val]? = some m := by
    unfold Slice.index_usize at read
    split at read
    · simp at read
    · rename_i y there
      rw [← ok_injective read]
      exact there
  rw [← ok_injective cast] at key
  unfold bald_resolve_shards.keyed_row at row
  obtain ⟨_,_,row⟩ := PartialLoop.bound row
  rw [keyless _ _ _ got key,ite_eq_left rfl] at row
  obtain ⟨_,_,last⟩ := PartialLoop.bound row
  cases ok_injective last
  rfl

/-- The entry clause of DriverBindOrigins.Numbering for a reached cursor. -/
abbrev Entry (us : List (BaldStage.Parsed τ)) (d : Region ω) (keyOf : KeyFn K)
    (rows : Nat → FileRows (σ := ρ) K) (v : ShardSymbols) (f : Nat) (a : Std.Usize) : Prop :=
  ∃ u, ∃ i : Std.Usize, ∃ w r, us[f]? = some u ∧ i.val < (rows f).metas.val.length ∧
    (shared keyOf).next (rows f) i = ok (w,r) ∧
    w.slot = 0#u32 ∧ v.occurrences.val[a.val]? = some w.entry ∧
    ∃ occ, (d.entries f)[(d.place (f,a.val)).2]? = some occ ∧ occ.sym = w.entry.sym

set_option maxHeartbeats 1000000 in
private theorem prepared (files : Files us infos inputs d keyOf rows)
    (storage : Storage occ us d keyOf rows) {f : Nat} (hf : f < us.length) :
    ∃ xs offsets lo hi mask, occ.per_file.val[f]? = some (xs,offsets) ∧ occ.unkeyed.val[f]? = some mask ∧
      offsets.1.val[d.shard.val]? = some lo ∧ offsets.2.val[d.shard.val]? = some hi ∧
      d.span f = (0,hi.val - lo.val) ∧
      ∀ a : Std.Usize, a.val < hi.val - lo.val →
        mask.val.testBit d.shard.val = true ∧
        ∀ v : ShardSymbols, v.occurrences.val = (xs.val.drop lo.val).take (hi.val - lo.val) →
          identity v a = ok (identityAt us (d.index us) (f,a.val)) ∧ Entry us d keyOf rows v f a := by
  have file := List.getElem?_eq_getElem hf
  have h := files.scattered f _ file
  obtain ⟨bounds,origin,old,slots,out,os,xs,parts,ran,get,mask,post,pre,copy⟩ := storage.file f hf
  obtain ⟨lo,atLo,low⟩ := parts.starts d.shard.val files.shard.le
  obtain ⟨hi,atHi,high⟩ := parts.ends d.shard.val files.shard
  refine ⟨_,_,lo,hi,_,get,mask,atLo,atHi,?_,?_⟩
  · simp [Region.span,Region.bounds,post,List.getD_eq_getElem?_getD,atLo,atHi]
  let l := (rows f).metas.val.map (·.h.val % 16)
  have len : l.length = (rows f).metas.val.length := by simp [l]
  have small : ∀ t ∈ l, t < 16 := by
    intro t ht
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp ht
    exact Nat.mod_lt _ (by decide)
  obtain ⟨placed,_,_,bit,good⟩ := bald_resolve_names.scatteredAt parts.intervals
    (witnessed keyOf (rows f) h.few h.lens)
    small (by change _ = l.length; rw [len]; simp) parts.starts rfl ran
  intro a ha
  have highBound : hi.val = origin d.shard.val + before l d.shard.val l.length := high
  have inside : lo.val + a.val ∈ List.range' (origin d.shard.val) (before l d.shard.val l.length) :=
    List.mem_range'_1.mpr (by omega)
  obtain ⟨i,atI,rank⟩ := offset (l := l) (s := d.shard.val) (j := a.val) (by
    rw [bald_resolve_names.base_next]; omega)
  have lt := (List.getElem?_eq_some_iff.mp atI).1
  obtain ⟨⟨m,pos,tells⟩,j,jval,next_⟩ := good i lt
  have zero := slot_zero (keys := keyOf) (r := rows f) (storage.keyless f hf) next_
  refine ⟨(bit _).mpr ⟨i,atI,zero⟩,?_⟩
  intro v part
  have here := placed i _ atI
  rw [← low,rank] at here
  have inSlice : v.occurrences.val[a.val]? = some (rowOf keyOf (rows f) i).entry := by
    rw [part,List.getElem?_take_of_lt ha,List.getElem?_drop]
    exact (pre _ files.shard _ inside).trans here
  have same := copy _ files.shard _ inside
  simp only [here,Option.map_some] at same
  obtain ⟨y,atY,sym⟩ := Option.map_eq_some_iff.mp same
  refine ⟨?_,_,j,_,_,file,by rw [jval]; exact lt.trans_eq len,next_,zero,inSlice,y,?_,sym⟩
  · rw [bald_resolve_shards.identity_reads tells inSlice,ite_eq_left zero]
    have symbol := tells.sym
    rw [h.first] at symbol
    have indexEq : d.index us (f,a.val) = i := by
      simp [Region.index,file,Region.entries,Region.place,Region.bounds,post,
        List.getD_eq_getElem?_getD,atLo,atY,sym,symbol]
    rw [h.metadata,List.getElem?_map] at pos
    obtain ⟨_,atMeta,rfl⟩ := Option.map_eq_some_iff.mp pos
    simp [identityAt,indexEq,file,atMeta,convertMeta]
  · simpa [Region.entries,Region.place,Region.bounds,post,List.getD_eq_getElem?_getD,atLo] using atY

/-- The translated cursor reads precisely the original metadata at the
post-store symbol. An ineligible enter can retain a stale cursor only when
the slice is empty, so its identity method is never required there. -/
theorem reads {phase : Phase1} {s : Nat} {ahead : Bool}
    (files : Files us infos inputs d keyOf rows)
    (storage : Storage phase.toOccurrences us d keyOf rows)
    (hs : s < 16) (same : d.shard = DriverBindNumbering.index s) :
    Reads (symbols phase s ahead) d.span (identityAt us (d.index us)) := by
  intro w f r v run
  have step := bald_resolve_shards.enter_reads (by
    change (DriverBindNumbering.index s).val < 16
    exact (shard_index hs).trans_lt hs) run
  simp only [view,symbols,← same] at step
  rcases step with ⟨k,get,off,rfl,_⟩ | ⟨xs,os,lo,hi,get,low,high,start,len,part,_⟩
  · have hf := (List.getElem?_eq_some_iff.mp get).1.trans_eq storage.masks
    obtain ⟨_,_,lo,hi,_,_,here,_,_,span,active⟩ := prepared files storage hf
    cases Option.some.inj (here.symm.trans get)
    have zero : hi.val - lo.val = 0 := by
      by_contra h
      have set := (active 0#usize (Nat.pos_of_ne_zero h)).1
      simp [off] at set
    rw [span,zero]
    exact ⟨rfl, fun a ha => False.elim (Nat.not_lt_zero a.val ha)⟩
  · have hf := (List.getElem?_eq_some_iff.mp get).1.trans_eq storage.count
    obtain ⟨_,_,_,_,_,here,_,first,last,span,active⟩ := prepared files storage hf
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (here.symm.trans get))
    cases Option.some.inj (first.symm.trans low)
    cases Option.some.inj (last.symm.trans high)
    refine ⟨by rw [start,len,span],?_⟩
    intro a ha o ran
    rw [len] at ha
    exact ok_injective (ran.symm.trans ((active a ha).2
      {symbols phase s ahead with file := v.file, occurrences := v.occurrences} part).1)

/-- With an active mask, successful identity itself bounds the index in
the fresh slice. No stop guard is needed on this particular path. -/
theorem prepared_entry {phase : Phase1} {s : Nat} {ahead : Bool}
    (files : Files us infos inputs d keyOf rows)
    (storage : Storage phase.toOccurrences us d keyOf rows)
    (hs : s < 16) (same : d.shard = DriverBindNumbering.index s)
    {w : DriverBindNumbering.Walk} {f : Std.Usize} {r v a o mask}
    (on_ : phase.unkeyed.val[f.val]? = some mask) (bit : mask.val.testBit s = true)
    (run : enter (view (symbols phase s ahead) w) f = ok (r,v))
    (read : identity v a = ok o) :
    Entry us d keyOf rows v f.val a := by
  have step := bald_resolve_shards.enter_reads (by
    change (DriverBindNumbering.index s).val < 16
    exact (shard_index hs).trans_lt hs) run
  simp only [view,symbols,← same] at step
  rcases step with ⟨k,get,off,_⟩ | ⟨xs,os,lo,hi,get,low,high,_,_,part,_⟩
  · rw [on_] at get
    cases Option.some.inj get
    rw [same,shard_index hs,bit] at off
    cases off
  have hf := (List.getElem?_eq_some_iff.mp get).1.trans_eq storage.count
  obtain ⟨_,_,_,_,_,here,_,first,last,_,active⟩ := prepared files storage hf
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (here.symm.trans get))
  cases Option.some.inj (first.symm.trans low)
  cases Option.some.inj (last.symm.trans high)
  have ha : a.val < v.occurrences.val.length := by
    unfold identity at read
    obtain ⟨_,idx,_⟩ := PartialLoop.bound read
    unfold Slice.index_usize at idx
    split at idx
    · simp at idx
    · rename_i _ there
      exact (List.getElem?_eq_some_iff.mp there).1
  rw [part,List.length_take] at ha
  exact ((active a (lt_of_lt_of_le ha (min_le_left _ _))).2 v part).2

#print axioms Storage.scattered
#print axioms reads
#print axioms prepared_entry

end DriverNumberedOrigins
