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
  loaded := loaded
  room := room
  short := short
  exact := exact_

/-- The output record `f` is the piece at `at_`. It takes its bytes from one of the sections `ps`: an FDE from the one where the reference reads
the record of a function that the link keeps, and the CIE from any. -/
inductive Shown (files : List ByteArray) (ps : List Part) (kept : Nat → Bool) (id : Part → InputSectionId) (l : LinkPlan.Layout) : Frag → Nat × Piece → Prop
  | cie {f at_} {p : Part} : f.out_off.val = at_ → f.len.val = Cfi.cie.length → f.kind = .Cie 0#u32 →
      f.section = id p → f.in_off.val = 0 → p ∈ ps → FrameReads.Valid files p → Shown files ps kept id l f (at_,.cie Cfi.cie)
  | fde {f at_} {p : Part} {i : FrameParse.Item} {r} : f.out_off.val = at_ → f.len.val = 16+r.instructions.length → f.kind = .Fde 0#u32 27#u8 →
      f.section = id p → f.in_off.val = i.start.val → p ∈ ps → FrameReads.Shows files (p,i) r → kept r.code = true → Shown files ps kept id l f (at_,.fde Cfi.cie 0 (Audit.placed l r))

/-- The collector's records are where the writer looks for them (`FrameStored.Link.places`). -/
theorem shown_places {files : List ByteArray} {parts : List Part} {kept : Nat → Bool} {id : Part → InputSectionId} {l : LinkPlan.Layout} : ∀ {fs : List Frag} {ps : List (Nat × Piece)},
    List.Forall₂ (Shown files parts kept id l) fs ps → fs.map (fun f => (f.out_off.val,f.len.val)) = ps.map fun s => (s.1,s.2.size)
  | _, _, .nil => rfl
  | _, _, .cons one rest => by
    rw [List.map_cons,List.map_cons,shown_places rest]
    cases one with
    | cie at_ len _ _ _ _ _ => rw [at_,len]; rfl
    | fde at_ len _ _ _ _ _ _ => rw [at_,len]; rfl

/-- What the walk gave for the section `p`. -/
def Parsed (files : List ByteArray) (kept : Nat → Bool) (id : Part → InputSectionId) (k : K) (p : Part) (x : FrameSerial.Input K) : Prop :=
  FrameReads.Walked files kept p x.fdes ∧ x.file = id p ∧ x.key = k ∧ x.stop = 24#usize ∧ x.cie = ⟨0#u32,27#u8,false⟩ ∧
    ∀ i ∈ x.fdes, i.stop.val < 2^32

/-- The input record `it` is the reference's record `r`. -/
def Comes (files : List ByteArray) (ps : List Part) (id : Part → InputSectionId) (it : Item K) (r : Frames.Record) : Prop :=
  ∃ p i, p ∈ ps ∧ FrameReads.Shows files (p,i) r ∧ it.file = id p ∧ it.record.in_off.val = i.start.val ∧ it.record.len.val = 16+r.instructions.length ∧
    isFde it.record = true ∧ it.record.pc_enc = 27#u8

omit [DecidableEq K] in
theorem comes {files : List ByteArray} {kept : Nat → Bool} {id : Part → InputSectionId} {k : K} {ps : List Part}
    {xs : List (FrameSerial.Input K)} {rss : List (List Frames.Record)} (read : List.Forall₂ (FrameReads.Gave files) ps rss)
    (parsed : List.Forall₂ (Parsed files kept id k) ps xs) :
    List.Forall₂ (Comes files ps id) (xs.flatMap FrameSerial.Input.live) (rss.flatten.filter fun r => kept r.code) := by
  have walked : List.Forall₂ (FrameReads.Walked files kept) ps (xs.map (·.fdes)) := by
    rw [List.forall₂_map_right_iff]; exact parsed.imp fun _ _ h => h.1
  have shown := FrameReads.link_live read walked
  have same : ∀ {qs : List Part} {xs : List (FrameSerial.Input K)}, List.Forall₂ (Parsed files kept id k) qs xs → (∀ q ∈ qs, q ∈ ps) →
      List.Forall₂ (fun (it : Item K) (y : Part × FrameParse.Item) => y.1 ∈ ps ∧ y.2.stop.val < 2^32 ∧ it.file = id y.1 ∧
        it.record = FrameParse.record y.2.start y.2.stop 0#u32 27#u8 .Fde)
        (xs.flatMap FrameSerial.Input.live) ((qs.zip (xs.map (·.fdes))).flatMap fun x => FrameReads.live x.1 x.2) := by
    intro qs xs h all
    induction h with
    | nil => exact .nil
    | @cons p x qs xs one _ ih =>
      simp only [List.flatMap_cons,List.map_cons,List.zip_cons_cons]
      refine List.rel_append ?_ (ih fun q m => all q (List.mem_cons_of_mem _ m))
      obtain ⟨_,file,_,_,cie,small⟩ := one
      unfold FrameSerial.Input.live FrameSerial.Input.kept FrameParse.kept FrameReads.live
      rw [List.map_map,List.forall₂_map_left_iff,List.forall₂_map_right_iff,List.forall₂_same]
      intro i m
      exact ⟨all p (by simp),small i (List.mem_of_mem_filter m),file,by rw [Function.comp,cie]⟩
  have pairs := same parsed fun _ h => h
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
    obtain ⟨mine,small,file,is⟩ := one
    obtain ⟨p,i⟩ := y
    have size : i.stop.val = i.start.val + 16 + r.instructions.length := by obtain ⟨_,_,_,_,_,_,size,_⟩ := first; exact size
    refine ⟨p,i,mine,first,file,?_,?_,by rw [is]; rfl,by rw [is]; rfl⟩
    · rw [is]
      exact (FrameParse.thin (v := i.start) (by simp only at small; omega)).2
    · rw [is]
      simp only [FrameParse.record,UScalar.ofNatCore_val_eq]
      simp only at small
      rw [Nat.mod_eq_of_lt (by omega)]; omega

omit [DecidableEq K] in
private theorem shown_fdes {files : List ByteArray} {ps : List Part} {kept : Nat → Bool} {id : Part → InputSectionId} (l : LinkPlan.Layout) :
    ∀ {fs : List Frag} {its : List (Item K)} {rs : List Frames.Record} {off stop : Nat}, List.Forall₂ FrameGather.Draws fs (its.map (·,0)) →
      List.Forall₂ (Comes files ps id) its rs → (∀ r ∈ rs, kept r.code = true) → FrameCollect.Tight off fs stop →
      List.Forall₂ (Shown files ps kept id l) fs (spots off (rs.map fun r => .fde Cfi.cie 0 (Audit.placed l r))) ∧
        stop = off + ((rs.map fun r => Piece.fde Cfi.cie 0 (Audit.placed l r)).map Piece.size).sum
  | _, [], _, _, _, .nil, .nil, _, h => ⟨.nil,by simpa [FrameCollect.Tight] using h⟩
  | f :: fs, it :: its, r :: rs, off, stop, .cons one more, .cons comes_ rest, live, h => by
    obtain ⟨p,i,mine,shows_,file,in_,len,fde,enc⟩ := comes_
    obtain ⟨section_,in_off,len_,kind⟩ := one
    simp only at section_ in_off len_ kind
    rw [fde,ite_eq_left rfl,enc] at kind
    obtain ⟨c,kind,zero⟩ := kind
    obtain rfl : c = 0#u32 := UScalar.eq_of_val_eq zero
    obtain ⟨at_,h⟩ := h
    obtain ⟨tail,sum⟩ := shown_fdes l more rest (fun r m => live r (by simp [m])) h
    have size : f.len.val = 16+r.instructions.length := by rw [len_,len]
    refine ⟨.cons (.fde at_ size kind (section_.trans file) (by rw [in_off,in_]) mine shows_ (live r (by simp))) ?_,?_⟩
    · have : (Piece.fde Cfi.cie 0 (Audit.placed l r)).size = f.len.val := size.symm
      simpa only [List.map_cons,this] using tail
    · rw [sum,size]
      simp only [List.map_cons,List.sum_cons,Piece.size,Audit.placed]; omega

omit [ForeignCalls σ] in
/-- **What the collector returns are the records of the reference**: one CIE and then each record whose code the
link keeps, in order and without gaps, and nothing if there is none. -/
theorem gathered {files : List ByteArray} {kept : Nat → Bool} {id : Part → InputSectionId} {k : K} {ps : List Part}
    {xs : List (FrameSerial.Input K)} {rss : List (List Frames.Record)} (read : List.Forall₂ (FrameReads.Gave files) ps rss)
    (parsed : List.Forall₂ (Parsed files kept id k) ps xs) {eh : EhFrames} (made : FrameSerial.Made eh xs) (l : LinkPlan.Layout) :
      let rs := rss.flatten.filter fun r => kept r.code
      if rs = [] then eh.frags.val = [] ∧ eh.size.val = 0 ∧ eh.fde_count.val = 0
      else List.Forall₂ (Shown files ps kept id l) eh.frags.val (spots 0 (pieces l rs)) ∧
        eh.size.val = ((pieces l rs).map Piece.size).sum + 4 ∧ eh.fde_count.val = rs.length := by
  obtain ⟨out',good,linked,fdes_,from_⟩ := made
  have records_ := comes read parsed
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
  · obtain ⟨x,mx,takes,file,_,cie⟩ := from_ (c,0) (by rw [shape]; simp)
    obtain ⟨_,stop,num⟩ := info x mx
    have cie := cie no
    have some_ : ¬rs = [] := by
      intro empty
      have : xs.flatMap FrameSerial.Input.live = [] := by
        rw [← fdes_]; exact List.length_eq_zero_iff.mp (by rw [count]; exact congrArg List.length empty)
      have := List.flatMap_eq_nil_iff.mp this x mx
      exact takes (by simpa [FrameSerial.Input.live] using this)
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
    obtain ⟨section_,in_,len,kind⟩ := first
    simp only at section_ in_ len kind
    rw [no,ite_eq_right Bool.false_ne_true] at kind
    obtain ⟨a,kind,plain⟩ := kind
    obtain rfl : a = 0#u32 := plain (by rw [cie,num]; rfl)
    obtain ⟨i,lt,here⟩ := List.getElem_of_mem mx
    have ps_ : i < ps.length := by rw [parsed.length_eq]; exact lt
    have its := ((List.forall₂_iff_get.mp parsed).2 i ps_ lt).2.1
    simp only [List.get_eq_getElem,here] at its
    have valid_ : ∀ i (a : i < ps.length) (b : i < xs.length), xs[i] = x → FrameReads.Valid files ps[i] := by
      intro i a b here
      have walked := ((List.forall₂_iff_get.mp parsed).2 i a b).1
      have gave := (List.forall₂_iff_get.mp read).2 i a (read.length_eq ▸ a)
      simp only [List.get_eq_getElem,here] at walked gave
      refine FrameReads.some_valid gave walked fun none_ => takes ?_
      simp [FrameSerial.Input.kept,FrameParse.kept,none_]
    have long_ : f.len.val = 24 := by
      have : c.record.len.val = 24 := by rw [cie,num,stop]; rfl
      rw [len]; exact this
    obtain ⟨tail,sum⟩ := shown_fdes l rest records_ (fun r m => (List.mem_filter.mp m).2) tight
    refine ⟨.cons (.cie at_ long_ kind (section_.trans (file.trans its)) (by rw [in_,cie]; simp [FrameParse.cie,FrameParse.record,UScalar.cast_val_eq]) (List.getElem_mem ps_) (valid_ i ps_ lt here)) ?_,?_,by rw [number,count]⟩
    · rw [long_] at tail; exact tail
    · rw [size,sum,long_]
      simp only [rs,pieces,List.map_cons,List.sum_cons,Piece.size]
      have : Cfi.cie.length = 24 := rfl
      omega

#print axioms records
#print axioms gathered
#print axioms shown_places
#print axioms comes
end FrameRecords
