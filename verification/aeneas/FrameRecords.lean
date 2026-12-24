import FrameClaims
import FrameReads
import FrameSerial

/-! The records that the collector keeps are the ones that `FrameClaims.Records` asks for. -/
open Aeneas Aeneas.Std Result
open LinkObjects LinkReference LinkReference.Frames Relr.Elf
open bald_eh_frame_collect bald_eh_frame_collect.bald_layout_script_types bald_eh_frame_collect.bald_input_types
open FrameImage FrameIndexed
open FrameGather (isFde Item)
namespace FrameRecords
variable {σ : Type} [bald_eh_frame_collect.Foreign σ] [bald_eh_frame_collect.ForeignCalls σ] {K : Type} [DecidableEq K]

/-- One CIE, and then an FDE for each of these records at its place in the layout `l`. -/
def pieces (l : LinkPlan.Layout) (rs : List Frames.Record) : List Piece := .cie Cfi.cie :: rs.map fun r => .fde Cfi.cie 0 (Audit.placed l r)

theorem spots_fde (l : LinkPlan.Layout) : ∀ (rs : List Frames.Record) (off at_ : Nat) (p : Piece),
    (at_,p) ∈ spots off (rs.map fun r => .fde Cfi.cie 0 (Audit.placed l r)) → ∃ r ∈ rs, p = .fde Cfi.cie 0 (Audit.placed l r)
  | [], _, _, _, h => by simp [spots] at h
  | r :: rs, off, at_, p, h => by
    rcases List.mem_cons.mp h with e | h
    · exact ⟨r,by simp,congrArg Prod.snd e⟩
    · exact (spots_fde l rs _ at_ p h).imp fun _ h => h.imp_left (List.mem_cons_of_mem _)

/-- What the layout has to do for `FrameClaims.Records`: room for the records and one row of the index for each. -/
theorem records {x : Audit.Input} {l : LinkPlan.Layout} {o e : bald_output_apply_types.bald_layout_merge_types.OutputSection} {r : Request}
    (ok : Audit.prepare r = .ok x) (some_ : x.records ≠ []) (low : ∀ a ∈ x.records, (Audit.placed l a).span.start < 2^64)
    (sorted : (LinkReference.Frames.index (pieceRows o.addr.val (spots 0 (pieces l x.records)))).Pairwise LinkObjects.Unwind.Before)
    (loaded : o.flags.val &&& 2 ≠ 0 ∧ e.flags.val &&& 2 ≠ 0) (room : ((pieces l x.records).map Piece.size).sum+4 ≤ o.size.val)
    (short : ((pieces l x.records).map Piece.size).sum+4 < 2^32) (exact_ : e.size.val = 12+x.records.length*8) :
    FrameClaims.Records x l o e (pieces l x.records) where
  regular := by
    refine FrameInputs.regular l _ (by simpa using some_) fun p m => ?_
    obtain ⟨a,member,rfl⟩ := List.mem_map.mp m
    exact ⟨_,_,a,rfl,FrameInputs.prepared ok a member,low a member⟩
  starts := ⟨_,_,rfl⟩
  cies := by
    intro off c origin a h
    rcases List.mem_cons.mp h with e | h
    · simp at e
    · obtain ⟨b,_,is⟩ := spots_fde l _ _ _ _ h
      cases is
      exact ⟨by simp [pieces,spots],Nat.zero_le _⟩
  same := by simp [pieces,owned,List.filterMap_map,Function.comp_def]
  sorted := sorted
  loaded := loaded
  room := room
  short := short
  exact := exact_

/-- The output record `f` is the piece at `at_`. An FDE takes its bytes from the section where the reference reads the record. -/
inductive Shown (files : List ByteArray) (id : Part → InputSectionId) (l : LinkPlan.Layout) : Frag → Nat × Piece → Prop
  | cie {f at_ kind} : f.out_off.val = at_ → f.len.val = Cfi.cie.length → f.kind = .Cie kind → Shown files id l f (at_,.cie Cfi.cie)
  | fde {f at_ enc} {p : Part} {i : FrameParse.Item} {r} : f.out_off.val = at_ → f.len.val = 16+r.instructions.length → f.kind = .Fde 0#u32 enc →
      f.section = id p → f.in_off.val = i.start.val → FrameReads.Shows files (p,i) r → Shown files id l f (at_,.fde Cfi.cie 0 (Audit.placed l r))

/-- What the walk gave for the section `p`. -/
def Parsed (files : List ByteArray) (kept : Nat → Bool) (id : Part → InputSectionId) (k : K) (p : Part) (x : FrameSerial.Input K) : Prop :=
  FrameReads.Walked files kept p x.fdes ∧ x.file = id p ∧ x.key = k ∧ x.stop = 24#usize ∧ x.cie = ⟨0#u32,27#u8,false⟩ ∧
    ∀ i ∈ x.fdes, i.stop.val < 2^32

/-- The input record `it` is the reference's record `r`. -/
def Comes (files : List ByteArray) (id : Part → InputSectionId) (it : Item K) (r : Frames.Record) : Prop :=
  ∃ p i, FrameReads.Shows files (p,i) r ∧ it.file = id p ∧ it.record.in_off.val = i.start.val ∧ it.record.len.val = 16+r.instructions.length ∧
    isFde it.record = true

omit [DecidableEq K] in
theorem comes {files : List ByteArray} {kept : Nat → Bool} {id : Part → InputSectionId} {k : K} {ps : List Part}
    {xs : List (FrameSerial.Input K)} {rss : List (List Frames.Record)} (read : ps.mapM (Frames.read files) = .ok rss)
    (parsed : List.Forall₂ (Parsed files kept id k) ps xs) :
    List.Forall₂ (Comes files id) (xs.flatMap FrameSerial.Input.live) (rss.flatten.filter fun r => kept r.code) := by
  have walked : List.Forall₂ (FrameReads.Walked files kept) ps (xs.map (·.fdes)) := by
    rw [List.forall₂_map_right_iff]; exact parsed.imp fun _ _ h => h.1
  have shown := FrameReads.link_live read walked
  have same : ∀ {ps : List Part} {xs : List (FrameSerial.Input K)}, List.Forall₂ (Parsed files kept id k) ps xs →
      List.Forall₂ (fun (it : Item K) (y : Part × FrameParse.Item) => y.2.stop.val < 2^32 ∧ it.file = id y.1 ∧
        it.record = FrameParse.record y.2.start y.2.stop 0#u32 27#u8 .Fde)
        (xs.flatMap FrameSerial.Input.live) ((ps.zip (xs.map (·.fdes))).flatMap fun x => FrameReads.live x.1 x.2) := by
    intro ps xs h
    induction h with
    | nil => exact .nil
    | @cons p x ps xs one _ ih =>
      simp only [List.flatMap_cons,List.map_cons,List.zip_cons_cons]
      refine List.rel_append ?_ ih
      obtain ⟨_,file,_,_,cie,small⟩ := one
      unfold FrameSerial.Input.live FrameSerial.Input.kept FrameParse.kept FrameReads.live
      rw [List.map_map,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
      intro i m
      exact ⟨small i (List.mem_of_mem_filter m),file,by rw [Function.comp,cie]⟩
  have pairs := same parsed
  clear same walked read parsed
  revert shown pairs
  generalize (ps.zip (xs.map (·.fdes))).flatMap (fun x => FrameReads.live x.1 x.2) = ys
  generalize xs.flatMap FrameSerial.Input.live = its
  generalize (rss.flatten.filter fun r => kept r.code) = rs
  intro shown pairs
  induction pairs generalizing rs with
  | nil => cases shown; exact .nil
  | @cons it y its ys one _ ih =>
    cases shown with
    | @cons _ r _ _ first rest =>
    refine .cons ?_ (ih _ rest)
    obtain ⟨small,file,is⟩ := one
    obtain ⟨p,i⟩ := y
    have size : i.stop.val = i.start.val + 16 + r.instructions.length := by obtain ⟨_,_,_,_,_,_,size,_⟩ := first; exact size
    refine ⟨p,i,first,file,?_,?_,by rw [is]; rfl⟩
    · rw [is]
      exact (FrameParse.thin (v := i.start) (by simp only at small; omega)).2
    · rw [is]
      simp only [FrameParse.record,UScalar.ofNatCore_val_eq]
      simp only at small
      rw [Nat.mod_eq_of_lt (by omega)]; omega

omit [DecidableEq K] in
private theorem shown_fdes {files : List ByteArray} {id : Part → InputSectionId} (l : LinkPlan.Layout) :
    ∀ {fs : List Frag} {its : List (Item K)} {rs : List Frames.Record} {off stop : Nat}, List.Forall₂ FrameGather.Draws fs (its.map (·,0)) →
      List.Forall₂ (Comes files id) its rs → FrameCollect.Tight off fs stop →
      List.Forall₂ (Shown files id l) fs (spots off (rs.map fun r => .fde Cfi.cie 0 (Audit.placed l r))) ∧
        stop = off + ((rs.map fun r => Piece.fde Cfi.cie 0 (Audit.placed l r)).map Piece.size).sum
  | _, [], _, _, _, .nil, .nil, h => ⟨.nil,by simpa [FrameCollect.Tight] using h⟩
  | f :: fs, it :: its, r :: rs, off, stop, .cons one more, .cons comes_ rest, h => by
    obtain ⟨p,i,shows_,file,in_,len,fde⟩ := comes_
    obtain ⟨section_,in_off,len_,kind⟩ := one
    simp only at section_ in_off len_ kind
    rw [fde,ite_eq_left rfl] at kind
    obtain ⟨c,kind,zero⟩ := kind
    obtain rfl : c = 0#u32 := UScalar.eq_of_val_eq zero
    obtain ⟨at_,h⟩ := h
    obtain ⟨tail,sum⟩ := shown_fdes l more rest h
    have size : f.len.val = 16+r.instructions.length := by rw [len_,len]
    refine ⟨.cons (.fde at_ size kind (section_.trans file) (by rw [in_off,in_]) shows_) ?_,?_⟩
    · have : (Piece.fde Cfi.cie 0 (Audit.placed l r)).size = f.len.val := size.symm
      simpa only [List.map_cons,this] using tail
    · rw [sum,size]
      simp only [List.map_cons,List.sum_cons,Piece.size,Audit.placed]; omega

/-- **What the collector of a small link returns are the records of the reference**: one CIE and then each record whose code the
link keeps, in order and without gaps, and nothing if there is none. -/
theorem gathered {files : List ByteArray} {kept : Nat → Bool} {id : Part → InputSectionId} {k : K} {ps : List Part}
    {xs : List (FrameSerial.Input K)} {rss : List (List Frames.Record)} (read : ps.mapM (Frames.read files) = .ok rss)
    (parsed : List.Forall₂ (Parsed files kept id k) ps xs) (eq : core.cmp.Eq K) (hash : core.hash.Hash K)
    (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b))) (all : Slice InputSectionId)
    (out : alloc.vec.Vec (alloc.vec.Vec Rec × alloc.vec.Vec K)) (long : all.val.length = out.val.length)
    (gives : List.Forall₂ FrameSerial.Gives xs (all.val.zip out.val)) (few : FrameGather.count out.val < 2^32)
    (small : FrameGather.total out.val+4 < 2^64) (l : LinkPlan.Layout) :
    ∃ eh, collect_serial eq hash all out = ok (.Ok eh) ∧
      let rs := rss.flatten.filter fun r => kept r.code
      if rs = [] then eh.frags.val = [] ∧ eh.size.val = 0 ∧ eh.fde_count.val = 0
      else List.Forall₂ (Shown files id l) eh.frags.val (spots 0 (pieces l rs)) ∧
        eh.size.val = ((pieces l rs).map Piece.size).sum + 4 ∧ eh.fde_count.val = rs.length := by
  obtain ⟨eh,out',run,good,linked,fdes_,from_⟩ := FrameSerial.serial eq hash same all out long xs gives few small
  have records_ := comes read parsed
  refine ⟨eh,run,?_⟩
  intro rs
  have count := records_.length_eq
  rw [← fdes_] at records_ count
  have info : ∀ x ∈ xs, x.key = k ∧ x.stop = 24#usize ∧ x.cie = ⟨0#u32,27#u8,false⟩ := by
    intro x m
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem m
    have := (List.forall₂_iff_get.mp parsed).2 i (by rw [parsed.length_eq]; exact lt) lt
    exact ⟨this.2.2.1,this.2.2.2.1,this.2.2.2.2.1⟩
  have key : ∀ e ∈ out', e.1.key = k := fun e m => by
    obtain ⟨x,mx,_,_,key,_⟩ := from_ e m
    exact key.trans (info x mx).1
  have number : eh.fde_count.val = (FrameGather.fdes out').length := by
    rw [good.fdes,FrameGather.fdes,List.filter_map,List.length_map]; rfl
  rcases FrameSerial.shared linked key with none_ | ⟨c,no,shape⟩
  · subst none_
    have : rs = [] := List.length_eq_zero_iff.mp (by rw [← count]; rfl)
    rw [ite_eq_left this]
    have frags := good.frags
    refine ⟨?_,by simpa using good.size,by simpa [FrameGather.fdes] using number⟩
    generalize eh.frags.val = fs at frags ⊢
    cases frags; rfl
  · obtain ⟨x,mx,some_,file,_,cie⟩ := from_ (c,0) (by rw [shape]; simp)
    obtain ⟨_,stop,num⟩ := info x mx
    have cie := cie no
    have some_ : ¬rs = [] := by
      intro empty
      have : xs.flatMap FrameSerial.Input.live = [] := by
        rw [← fdes_]; exact List.length_eq_zero_iff.mp (by rw [count]; exact congrArg List.length empty)
      have := List.flatMap_eq_nil_iff.mp this x mx
      exact some_ (by simpa [FrameSerial.Input.live] using this)
    rw [ite_eq_right some_]
    have frags := good.frags
    have tight := good.tight
    have size := good.size
    rw [ite_eq_right (by rw [shape]; simp)] at size
    rw [shape] at frags
    generalize (out'.map (·.1.record.len.val)).sum = total at tight size
    generalize eh.frags.val = fs at frags tight ⊢
    cases frags with
    | @cons f _ _ _ first rest =>
    obtain ⟨at_,tight⟩ := tight
    obtain ⟨_,_,len,kind⟩ := first
    simp only at len kind
    rw [no,ite_eq_right Bool.false_ne_true] at kind
    obtain ⟨a,kind⟩ := kind
    have long_ : f.len.val = 24 := by
      have : c.record.len.val = 24 := by rw [cie,num,stop]; rfl
      rw [len]; exact this
    obtain ⟨tail,sum⟩ := shown_fdes l rest records_ tight
    refine ⟨.cons (.cie at_ long_ kind) ?_,?_,by rw [number,count]⟩
    · rw [long_] at tail; exact tail
    · rw [size,sum,long_]
      simp only [rs,pieces,List.map_cons,List.sum_cons,Piece.size]
      have : Cfi.cie.length = 24 := rfl
      omega

#print axioms records
#print axioms gathered
#print axioms comes
end FrameRecords
