import FrameServed
import FrameStored

/-! The assumption `FrameClaims.Writer` about the writer of unwind records, for links with an index and at least one live function. What is left
to assume is that the stage calls `write_eh_frame`, and what layout has settled for it (`Shipped`). -/
open Aeneas Aeneas.Std Result
open BaldStage LinkReference LinkReference.Frames
open FrameImage (Piece pieceRows spots owned)
open FrameClaims (Distance needed Records)
open FrameSections (Image bytes place)
open FrameStored (IsFile Settled Sourced)
namespace FrameShipped
variable {ρ : Type} [SharedTypes.Foreign ρ]
variable {σ : Type} [bald_output_apply_eh.Foreign σ] [bald_output_apply_eh.Calls σ]
variable {τ : Type} [_root_.bald_output_eh_record.Foreign τ] [_root_.bald_output_eh_record.Calls τ]
local notation "Out" => SharedTypes.bald_layout_merge_types.OutputSection

/-- The whole file. -/
def Is (b : ByteArray) (l : List Std.U8) : Prop := b.size = l.length ∧ IsFile b l

theorem byte {b : ByteArray} {i : Nat} (h : i < b.size) : b.data[i]? = some (b.get i h) := Array.getElem?_eq_getElem h

theorem Is.at {b : ByteArray} {l : List Std.U8} (h : Is b l) {i : Nat} (lt : i < b.size) : ∃ x, l[i]? = some x ∧ (b.get i lt).toNat = x.val := by
  have lt' : i < l.length := h.1 ▸ lt
  refine ⟨l[i],List.getElem?_eq_getElem lt',?_⟩
  have := h.2 i _ (List.getElem?_eq_getElem lt')
  unfold Relr.Elf.bytes at this
  rwa [dite_eq_left lt] at this

/-- Lists that agree at a byte stand for files that agree there. -/
theorem Is.same {b b' : ByteArray} {l l' : List Std.U8} (h : Is b l) (h' : Is b' l') (size : b.size = b'.size) {i : Nat} (eq : l[i]? = l'[i]?) :
    b.data[i]? = b'.data[i]? := by
  by_cases lt : i < b.size
  · have lt' : i < b'.size := size ▸ lt
    obtain ⟨x,hx,ex⟩ := h.at lt
    obtain ⟨y,hy,ey⟩ := h'.at lt'
    obtain rfl : x = y := by simpa [hx,hy] using eq
    rw [byte lt,byte lt',UInt8.toNat_inj.mp (ex.trans ey.symm)]
  · rw [Array.getElem?_eq_none (Nat.not_lt.mp lt),Array.getElem?_eq_none (by have := Nat.not_lt.mp lt; rw [size] at this; exact this)]

/-- Two slices, one after the other. -/
theorem two {s : Sections} {a : Addresses} {lo hi lo' hi' : Nat} (one : FrameTouches.Within s a lo hi) (other : FrameTouches.Within s a lo' hi')
    {old new : ByteArray} (size : new.size = old.size) (same : ∀ i, (i < lo ∨ hi ≤ i) → (i < lo' ∨ hi' ≤ i) → new.data[i]? = old.data[i]?) :
    FrameTouches.Writes s a old new := by
  let mid : ByteArray := ⟨Array.ofFn fun i : Fin old.size => if lo ≤ i.val ∧ i.val < hi then new.get i (by rw [size]; exact i.isLt) else old.get i i.isLt⟩
  have mids : mid.size = old.size := Array.size_ofFn
  have at_ (i : Nat) (lt : i < old.size) : mid.data[i]? = if lo ≤ i ∧ i < hi then new.data[i]? else old.data[i]? := by
    have : mid.data[i]? = some (if lo ≤ i ∧ i < hi then new.get i (by rw [size]; exact lt) else old.get i lt) := by
      simp only [mid,Array.getElem?_ofFn]; rw [dite_eq_left lt]
    rw [this]
    split
    · exact (byte _).symm
    · exact (byte _).symm
  have past (i : Nat) (ge : old.size ≤ i) : mid.data[i]? = none ∧ old.data[i]? = none ∧ new.data[i]? = none :=
    ⟨Array.getElem?_eq_none (by rw [← mids] at ge; exact ge),Array.getElem?_eq_none ge,Array.getElem?_eq_none (by rw [← size] at ge; exact ge)⟩
  refine .next one (mid := mid) ⟨mids,fun i out => ?_⟩ (.next other ⟨size.trans mids.symm,fun i out => ?_⟩ (.done _))
  · rcases Nat.lt_or_ge i old.size with lt | ge
    · rw [at_ i lt,ite_eq_right out]
    · rw [(past i ge).1,(past i ge).2.1]
  · rcases Nat.lt_or_ge i old.size with lt | ge
    · rw [at_ i lt]
      split
      · rfl
      · exact same i (by omega) (by omega)
    · rw [(past i ge).1,(past i ge).2.2]

/-- Stage 88 calls `write_eh_frame` for this link. It has no result for a file that no slice can hold. -/
structure Calls_ (s : Stages ρ) (p : BaldStage.Program ρ) (o : Sections) (a : Addresses) (par : bald_par.Par)
    (cache : bald_output_apply_eh.bald_input_cache_state.CacheRecorder (σ := σ)) (preserve : Bool)
    (files : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := σ)))
    (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) : Prop where
  /-- `HeaderClaim.extent` says this about the whole file. -/
  fits : a.finish ≤ Std.Usize.max
  most : ∀ {old new}, s.rewrite p o a old = some new → old.size ≤ Std.Usize.max
  each_ : ∀ old, a.finish ≤ old.size → old.size ≤ Std.Usize.max → ∃ out : Image, Is old (bytes out) ∧
    (∀ new, s.rewrite p o a old = some new → ∃ image, bald_output_apply_eh.write_eh_frame par cache preserve out files layout = ok (.Ok (),image) ∧ Is new (bytes image)) ∧
    ((∃ image, bald_output_apply_eh.write_eh_frame par cache preserve out files layout = ok (.Ok (),image)) → (s.rewrite p o a old).isSome)

/-- Stage 88 calls `write_eh_frame` for this link. -/
structure Shipped (s : Stages ρ) (p : BaldStage.Program ρ) (o : Sections) (a : Addresses) (fr hd : Out)
    (par : bald_par.Par) (cache : bald_output_apply_eh.bald_input_cache_state.CacheRecorder (σ := σ)) (preserve : Bool)
    (files : Slice (bald_output_apply_eh.bald_input_types.ObjectFile (σ := σ)))
    (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ)) (osec hdr : bald_output_apply_eh.bald_layout_merge_types.OutputSection (σ := σ))
    (c : _root_.bald_output_eh_record.FragContext (σ := τ)) : Prop where
  records : fr.addr = osec.addr ∧ fr.offset.val = place osec ∧ fr.size = osec.size
  index : hd.addr = hdr.addr ∧ hd.offset.val = place hdr ∧ hd.size.val = 12+8*layout.eh.fde_count.val
  settled : ∀ out : Image, a.finish ≤ (bytes out).length → Settled par cache out files layout osec hdr c
  calls : Calls_ (σ := σ) s p o a par cache preserve files layout

variable {s : Stages ρ} {files : CoreLink.Files} {args : List String} {d : Demand} {raw : List ByteArray} {m : Match} {p : BaldStage.Program ρ}
  {sizes : List Nat} {o : Sections} {a : Addresses} {t : Target} {g : Plan}

/-- Each function lies in a part of the program, below 2^63. -/
theorem functions {xs} (placed : Placed s files args d xs raw m p sizes o a t g) {x : Audit.Input} (job : t.job = x.job) (code : Audit.InCode x)
    (solid : ∀ r ∈ x.records, ∀ e ∈ g.entries, e.owner ≠ r.code) (u) (hu : u ∈ x.records) :
    FrameLoaded.Within a t g (Audit.placed (g.layout a t) u).span.start ∧ (Audit.placed (g.layout a t) u).span.start < 2^63 := by
  have addressed := placed.addressed
  have merged := placed.planned.merged
  have arranged := placed.planned.arranged
  obtain ⟨w,mw,id,_,_,_,fit⟩ := code u hu
  obtain ⟨z,mz,own,size⟩ := FrameApart.whole_code (g := g) (job ▸ mw) (id ▸ solid u hu)
  have mine : z ∈ g.parts t := List.mem_append_left _ mz
  have at_ := at_part (a := a) merged mine
  have here : (Audit.placed (g.layout a t) u).span.start = (LinkPlan.atId (g.layout a t) z.block.id).address+u.addend := by
    simp only [Audit.placed,own,id]
  refine ⟨.part (p := z) ?_ (by omega) (by omega),?_⟩
  · unfold Plan.whole
    split
    · exact mz
    · exact mine
  · obtain ⟨v,hv,inside,_⟩ := (fits arranged merged mine).inside
    rw [here,at_]
    unfold Plan.base
    split
    · rename_i v' hv'
      have := (addressed.same.2 _ _ _ hv hv').2.2.1
      have := (addressed.aligned z mz v' hv').2
      simp only; omega
    · rename_i none_
      have := (List.getElem?_eq_some_iff.mp hv).1
      rw [← addressed.same.1] at this
      exact absurd (List.getElem?_eq_none_iff.mp none_) (by omega)

/-- **`Writer` for one link.** -/
theorem writer {xs} (placed : Placed s files args d xs raw m p sizes o a t g) {x : Audit.Input} (runtime : t.runtime = some x) (asked : d.index = true)
    (some_ : x.records ≠ []) {q : SharedTypes.bald_layout_placement.Segment} (named : a.index = some q) {fr hd : Out} (framed : Framed o a q fr hd t.job.options.sharedCode)
    {ps : List Piece} (recs : Records x (g.layout a t) fr hd ps) (solid : ∀ r ∈ x.records, ∀ e ∈ g.entries, e.owner ≠ r.code)
    {par cache preserve inputs layout osec hdr} {c : _root_.bald_output_eh_record.FragContext (σ := τ)}
    (ship : Shipped (σ := σ) s p o a fr hd par cache preserve inputs layout osec hdr c) (sourced : Sourced layout osec c ps) : Nonempty (FrameClaims.Writer s d p o a t g) := by
  obtain ⟨job,code,one⟩ := FrameApart.linked placed.understood.asks placed.linked runtime placed.planned.knows.selects
  have addressed := placed.addressed
  have merged := placed.planned.merged
  have arranged := placed.planned.arranged
  have clear := FrameApart.functions_apart arranged merged addressed job code solid one
  obtain ⟨⟨addrO,offO,sizeO⟩,⟨addrE,offE,sizeE⟩,settled,calls⟩ := ship
  obtain ⟨i,j,frames,ati,atj⟩ := framed.sections
  have room := recs.room
  have exact_ := recs.exact
  -- Both sections lie in loads.
  have section_ (z) (hz : z ∈ [fr,hd]) : z.addr.val+z.size.val < 2^47 ∧ ∀ u, z.addr.val ≤ u → u ≤ z.addr.val+z.size.val → FrameLoaded.Within a t g u := by
    obtain ⟨bits,_,h,hm,cs⟩ := framed.kinds z hz
    have up := (cs.stored bits).1
    have start := cs.start
    obtain ⟨k,mk,same,_⟩ := of_roles hm
    rw [← same] at up start
    have ok := addressed.segments k mk
    have := ok.room; have := ok.low
    exact ⟨by omega,fun u lo hi => .load mk (by omega) (by omega)⟩
  obtain ⟨lowO,inO⟩ := section_ fr (by simp)
  obtain ⟨lowE,inE⟩ := section_ hd (by simp)
  have function_ := functions placed job code solid
  have rows (r) (hr : r ∈ pieceRows fr.addr.val (spots 0 ps)) : (∃ u ∈ x.records, r.span = (Audit.placed (g.layout a t) u).span) ∧
      fr.addr.val ≤ r.fde ∧ r.fde+8 ≤ fr.addr.val+fr.size.val := by
    refine ⟨?_,?_⟩
    · have : r.span ∈ (owned ps).map (·.2.span) := FrameImage.owned_spans fr.addr.val ps 0 ▸ List.mem_map_of_mem hr
      obtain ⟨v,mv,is⟩ := List.mem_map.mp this
      obtain ⟨u,mu,is'⟩ := List.mem_map.mp (recs.same.mem_iff.mpr (List.mem_map_of_mem (f := (·.2)) mv))
      exact ⟨u,mu,by rw [← is,is']⟩
    · obtain ⟨⟨off,z⟩,hz,is⟩ := List.mem_filterMap.mp hr
      obtain ⟨k,hk⟩ := List.getElem?_of_mem hz
      have := FrameThreadPlaces.spots_end ps 0 k off z hk
      cases z with
      | cie _ => cases is
      | fde _ _ v => cases is; simp only [FrameImage.Piece.size] at this; simp only; omega
  have needs (r) (hr : r ∈ needed fr.addr.val hd.addr.val ps) : (FrameLoaded.Within a t g r.dest ∧ FrameLoaded.Within a t g r.base) ∧ r.dest < 2^63 ∧ r.base < 2^63 := by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨⟨inO _ (Nat.le_refl _) (by simp only; omega),inE _ (by simp only; omega) (by simp only; omega)⟩,by simp only; omega,by simp only; omega⟩
    obtain ⟨v,hv,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨⟨u,mu,is⟩,lo,hi⟩ := rows v hv
    obtain ⟨w,low⟩ := function_ u mu
    rw [← is] at w low
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨⟨w,inO _ (by simp only; omega) (by simp only; omega)⟩,low,by simp only; omega⟩
    · exact ⟨⟨w,inE _ (Nat.le_refl _) (by simp only; omega)⟩,low,by simp only; omega⟩
    · exact ⟨⟨inO _ lo (by simp only; omega),inE _ (Nat.le_refl _) (by simp only; omega)⟩,by simp only; omega,by simp only; omega⟩
  have spread : FrameStored.Spread osec.addr.val hdr.addr.val ps := by
    rw [← addrO,← addrE]
    refine ⟨?_,fun r hr => (needs r hr).2⟩
    have perm : ((pieceRows fr.addr.val (spots 0 ps)).map (·.span.start)).Perm (x.records.map fun u => (Audit.placed (g.layout a t) u).span.start) := by
      have := congrArg (List.map (·.start)) (FrameImage.owned_spans fr.addr.val ps 0)
      simp only [List.map_map,Function.comp_def] at this
      rw [this]
      simpa only [List.map_map,Function.comp_def] using (recs.same.map (·.span.start)).symm
    refine perm.nodup_iff.mpr (List.pairwise_map.mpr (clear.imp_of_mem fun {u v} hu hv h e => ?_))
    obtain ⟨_,_,_,_,_,su,_⟩ := code u hu
    obtain ⟨_,_,_,_,_,sv,_⟩ := code v hv
    simp only [FrameApart.Clear,Audit.placed] at h e
    omega
  have good (old new : ByteArray) (big : a.finish ≤ old.size) (fresh : Fresh o a old) (ran : s.rewrite p o a old = some new) :
      FrameClaims.Stored fr hd ps new ∧ (∀ r ∈ needed fr.addr.val hd.addr.val ps, r.Fits) ∧ FrameTouches.Writes o a old new := by
    obtain ⟨out,isOut,goes,_⟩ := calls.each_ old big (calls.most ran)
    obtain ⟨image,run,isImage⟩ := goes new ran
    have link : FrameStored.Link par cache out inputs layout osec hdr c ps := ⟨settled out (isOut.1 ▸ big),sourced⟩
    have within := link.room.inside
    have first := link.first
    have zoneO (k : Nat) (lo : fr.offset.val ≤ k) (hi : k < fr.offset.val+fr.size.val) : frameZone o a k :=
      ⟨i,by simp [frames],fr,ati,(framed.kinds fr (by simp)).1,recs.loaded.1,lo,hi⟩
    obtain ⟨stored,fits_,size,others⟩ := FrameStored.stored link spread (o := fr) (e := hd) ⟨addrO,offO⟩ ⟨addrE,offE,sizeE⟩ (fun k lt => by
      have zero := fresh (place osec+k) (zoneO _ (by omega) (by rw [sizeO]; omega))
      have some_ : place osec+k < old.size := (Array.getElem?_eq_some_iff.mp zero).1
      obtain ⟨y,hy,is⟩ := isOut.at some_
      rw [byte some_,Option.some.injEq] at zero
      rw [hy,Option.some.injEq]
      refine UScalar.eq_of_val_eq ?_
      rw [← is,zero]; rfl) run isImage.2
    rw [← addrO,← addrE] at fits_
    refine ⟨stored,fits_,?_⟩
    have same : new.size = old.size := by rw [isImage.1,isOut.1,size]
    refine two (lo := fr.offset.val) (hi := fr.offset.val+layout.eh.size.val) (lo' := hd.offset.val) (hi' := hd.offset.val+hd.size.val)
      ⟨i,by simp [frames],fr,ati,(framed.kinds fr (by simp)).1,recs.loaded.1,Nat.le_refl _,by rw [sizeO]; omega⟩
      ⟨j,by simp [frames],hd,atj,(framed.kinds hd (by simp)).1,recs.loaded.2,Nat.le_refl _,Nat.le_refl _⟩ same fun k out1 out2 => ?_
    exact isImage.same isOut same (others k (by omega) (by omega))
  refine ⟨⟨needed fr.addr.val hd.addr.val ps,fun r hr => (needs r hr).1,fun _ => .inl asked,?_,?_,?_,?_,?_⟩⟩
  · intro old new big fresh ran
    obtain ⟨_,b,w⟩ := good old new big fresh ran
    exact ⟨w,b⟩
  · intro old big few reach
    obtain ⟨out,isOut,_,back⟩ := calls.each_ old big few
    exact back (FrameStored.completed ⟨settled out (isOut.1 ▸ big),sourced⟩ spread (by rw [← addrO,← addrE]; exact reach))
  · intro x' h _
    cases runtime.symm.trans h
    exact solid
  · intro x' h _ _
    cases runtime.symm.trans h
    refine ⟨q,named,fun fr' hd' framed' => ?_⟩
    obtain ⟨i',j',frames',ati',atj'⟩ := framed'.sections
    obtain ⟨rfl,rfl⟩ : i = i' ∧ j = j' := by simpa using frames.symm.trans frames'
    cases ati.symm.trans ati'
    cases atj.symm.trans atj'
    exact ⟨ps,recs,fun _ h => h,fun old new big fresh ran => (good old new big fresh ran).1⟩
  · intro x' h _ nothing
    cases runtime.symm.trans h
    exact absurd nothing some_

/-- The collector found the records `fs` in the sections `parts` of the files `link`, and layout passed them on as they are. -/
structure Collected (x : Audit.Input) (l : LinkPlan.Layout) (layout : bald_output_apply_eh.bald_output_eh_record.EhLayout (σ := σ))
    (c : _root_.bald_output_eh_record.FragContext (σ := τ)) (link : List ByteArray) (parts : List LinkObjects.Part)
    (id : LinkObjects.Part → _root_.bald_eh_frame_collect.bald_input_types.InputSectionId) (fs : List _root_.bald_eh_frame_collect.bald_layout_script_types.Frag) : Prop where
  shown : List.Forall₂ (FrameRecords.Shown link parts (fun code => x.job.parts.any fun p => p.block.id == code) id l) fs (spots 0 (FrameRecords.pieces l x.records))
  carried : c.layout.eh.frags.val = fs.map FrameServed.frag
  serves : ∀ p ∈ parts, ∃ s, s.id = FrameServed.ident (id p) ∧ FrameServed.Serves c link (fun code => x.job.parts.any fun p => p.block.id == code) l p s
  sum : layout.eh.size.val = ((FrameRecords.pieces l x.records).map Piece.size).sum+4
  small : layout.eh.size.val < 2^32-16

/-- **`Writer` for one link, from what the collector returned.** -/
theorem collected {xs} (placed : Placed s files args d xs raw m p sizes o a t g) {x : Audit.Input} (runtime : t.runtime = some x) (asked : d.index = true)
    (some_ : x.records ≠ []) {q : SharedTypes.bald_layout_placement.Segment} (named : a.index = some q) {fr hd : Out} (framed : Framed o a q fr hd t.job.options.sharedCode)
    (loaded : fr.flags.val &&& 2 ≠ 0 ∧ hd.flags.val &&& 2 ≠ 0) (solid : ∀ r ∈ x.records, ∀ e ∈ g.entries, e.owner ≠ r.code)
    {par cache preserve inputs layout osec hdr} {c : _root_.bald_output_eh_record.FragContext (σ := τ)}
    (ship : Shipped (σ := σ) s p o a fr hd par cache preserve inputs layout osec hdr c)
    {link parts id fs} (got : Collected x (g.layout a t) layout c link parts id fs) (count : layout.eh.fde_count.val = x.records.length) : Nonempty (FrameClaims.Writer s d p o a t g) := by
  obtain ⟨mode,ready⟩ : d.mode = .runtime ∧ Audit.prepare d.request = .ok x := by
    cases placed.planned.knows.selects with
    | ordinary => cases runtime
    | runtime mode ready => cases runtime; exact ⟨mode,ready⟩
  obtain ⟨job,code,_⟩ := FrameApart.linked placed.understood.asks placed.linked runtime placed.planned.knows.selects
  have low := fun u hu => (functions placed job code solid u hu).2
  obtain ⟨settled,room⟩ : (∃ out : Image, Settled par cache out inputs layout osec hdr c) ∧ layout.eh.size.val ≤ osec.size.val := by
    obtain ⟨out,isOut,_⟩ := ship.calls.each_ ⟨Array.replicate a.finish 0⟩ (by simp [ByteArray.size]) (by simpa [ByteArray.size] using ship.calls.fits)
    have settled := ship.settled out (by rw [← isOut.1]; simp [ByteArray.size])
    exact ⟨⟨out,settled⟩,by have := settled.room.inside; omega⟩
  obtain ⟨out,settled⟩ := settled
  have small := got.small
  have sum := got.sum
  have recs := FrameRecords.records (l := g.layout a t) ready some_ (fun u hu => by have := low u hu; omega) loaded (o := fr) (by rw [ship.records.2.2]; omega) (by omega)
    (e := hd) (by rw [ship.index.2.2,count]; omega)
  have high : fr.addr.val+fr.size.val < 2^47 := by
    obtain ⟨bits,_,h,hm,cs⟩ := framed.kinds fr (by simp)
    have up := (cs.stored bits).1
    have start := cs.start
    have ok := placed.addressed.segments h hm
    have := ok.room; have := ok.low
    omega
  have base : c.osec.addr.val+c.layout.eh.base.val = fr.addr.val := by
    rw [settled.same.addr,settled.same.base,ship.records.1]; simpa using settled.first
  have size := ship.records.2.2
  obtain ⟨places,sources⟩ := FrameServed.found got.serves got.shown got.carried (by omega) (by rw [base,size] at *; omega) low
  refine writer placed runtime asked some_ named framed recs solid ship ⟨places,sources,sum,?_⟩
  have rows := congrArg List.length (FrameImage.owned_spans osec.addr.val (FrameRecords.pieces (g.layout a t) x.records) 0)
  have same := recs.same.length_eq
  simp only [List.length_map] at rows same
  rw [count]; omega

#print axioms two
#print axioms functions
#print axioms writer
#print axioms collected
end FrameShipped
