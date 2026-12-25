import FrameEnded
import FrameWholeLink
import FrameTrack
import FrameRecords

/-! For a link with few records, `collect_with_policy` returns the records that the reference reads from the input files. -/
open Aeneas Aeneas.Std Result
open LinkObjects LinkReference LinkReference.Frames Relr.Elf Relr.Elf.Objects
open bald_eh_frame
open bald_eh_frame.bald_input_types (InputSectionId)
open FrameWholeLink (Finds count ident frag)
namespace FrameCollected
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The key of a CIE as the reference expects it. -/
def key : CieKey := ⟨.from (Cfi.cie.map fun n => (⟨BitVec.ofNat 8 n⟩ : Std.U8)) (by simp [Cfi.cie]; scalar_tac),none,.new _⟩

theorem byte (l : List Std.U8) (i : Nat) (h : i < l.length) : Relr.Elf.bytes (LinkBytes.bytes l) i = l[i].val := by
  unfold Relr.Elf.bytes
  rw [dite_eq_left_of_eq_true (eq_true (by simpa using h))]
  simp only [LinkBytes.bytes,ByteArray.get,List.data_toByteArray]
  simp only [List.getElem_toArray,List.getElem_map]
  rfl

/-- A section that the reference accepts begins with its CIE. -/
theorem lead {file : List Std.U8} {s : Section} {f : FileInfo} {ps : List Nat} {data : Slice Std.U8} (holds : EhFrame.Holds file s data)
    (big : s.size < 2^32-16) (valid : Cfi.valid (LinkBytes.bytes file) f s ps = true) : (data.val.take 24).map (·.val) = Cfi.cie := by
  have room := FrameParsed.room holds big valid
  have size := holds.length
  have fits := holds.1
  simp only [Cfi.valid,Bool.and_eq_true] at valid
  have cie := beq_iff_eq.mp valid.1.2
  rw [← cie,holds.2]
  refine List.ext_getElem (by simp [Relr.Store.read]; omega) fun i a b => ?_
  have i24 : i < 24 := by simp [Relr.Store.read] at b; exact b
  simp only [Relr.Store.read,List.getElem_map,List.getElem_take,List.getElem_drop,List.getElem_range]
  exact (byte file (s.start+i) (by omega)).symm

theorem same_key {data : Slice Std.U8} (h : (data.val.take 24).map (·.val) = Cfi.cie) : FrameSource.key data = key := by
  unfold FrameSource.key key
  congr 1
  refine Slice.ext _ _ ?_
  simp only [Slice.from_val,List.slice,List.drop_zero,Nat.sub_zero,← h,List.map_map]
  symm
  refine (List.map_congr_left fun b _ => ?_).trans (List.map_id _)
  exact UScalar.eq_of_val_eq (Nat.mod_eq_of_lt b.hBounds)

/-- Each FDE that the reference accepts names its code by a section symbol. -/
theorem section_symbols {b : ByteArray} {f : FileInfo} {s : Section} : ∀ {off : Nat} {ps : List Nat}, Cfi.records b f s off ps = true →
    ∀ p ∈ ps, ∃ sym, f.symbols[Relr.Elf.number b (p+12) 4]? = some sym ∧ sym.info = 3
  | _, [], _, _, mem => by cases mem
  | off, p :: ps, valid, q, mem => by
    rw [Cfi.records,Bool.and_eq_true] at valid
    rcases List.mem_cons.mp mem with rfl | mem
    · have first := valid.1
      simp only [Cfi.record,Cfi.codeRange,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Option.any_eq_true] at first
      obtain ⟨_,sym,at_,_,_,⟨⟨⟨⟨⟨⟨⟨⟨_,info⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := first
      exact ⟨sym,at_,info⟩
    · exact section_symbols valid.2 q mem

/-- What the parser of objects gives for the section `p` of the reference, `at_` for Bald. `link` are the bytes of the files, and the
link keeps the code sections of `kept`. The layout has a place for each section of the file. -/
structure Read (files : Slice bald_input_types.ObjectFile) (resolution : bald_resolve_types.Resolution)
    (placements : Slice (Slice bald_layout_placement.Placement)) (link : List ByteArray) (kept : Nat → Bool)
    (id : Part → _root_.bald_eh_frame_collect.bald_input_types.InputSectionId) (p : Part) (at_ : InputSectionId) : Prop where
  same : id p = ident at_
  opened : ∀ b f s, link[p.block.id/LinkIndex.stride]? = some b → readInfoAs 8 1 b = .ok f → f.sections[p.block.id%LinkIndex.stride]? = some s →
    ∃ obj placed data relas file rs home head, FrameSection.Reads (σ := σ) files placements at_ obj placed data relas ∧
      obj.elf32 = false ∧ obj.big_endian = false ∧ Slice.index_usize obj.sections (UScalar.cast .Usize at_.section) = ok head ∧
      FrameSource.Sound ⟨files,resolution,placements,at_.file,obj,placed,data,relas⟩ rs home ∧
      LinkBytes.bytes file = b ∧ EhFrame.Holds file s data ∧ s.size < 2^32-16 ∧
      (∀ i sym, f.symbols[i]? = some sym → sym.info = 3 → i < obj.first_global.val ∧
        FrameSource.drops placed.val (home i) = !kept (sym.sect+LinkIndex.stride*(p.block.id/LinkIndex.stride))) ∧
      List.Forall₂ (FrameParsed.Row b) (rs.map FrameSource.row) (rowOffsets f s) ∧
      obj.sections.val.length ≤ placed.val.length

/-- An end mark in the file is one for Bald. -/
theorem mark {file : List Std.U8} {s : Section} {data : Slice Std.U8} (holds : EhFrame.Holds file s data) (size : s.size = 4)
    (zeros : Relr.Store.read (bytes (LinkBytes.bytes file)) s.start 4 = [0,0,0,0]) : data.val = [0#u8,0#u8,0#u8,0#u8] := by
  have len := holds.length
  have fits := holds.1
  have same : data.val.map (·.val) = [0,0,0,0] := by
    rw [← zeros,holds.2]
    refine List.ext_getElem (by simp [Relr.Store.read]; omega) fun i a b => ?_
    simp only [Relr.Store.read,List.getElem_map,List.getElem_take,List.getElem_drop,List.getElem_range]
    have : i < 4 := by simpa [Relr.Store.read] using b
    exact (byte file (s.start+i) (by omega)).symm
  have : data.val.map (·.val) = [0#u8,0#u8,0#u8,0#u8].map (·.val) := by rw [same]; rfl
  exact List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) this

private theorem paired {α β : Type} {R : α → β → Prop} {x : α} : ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → x ∈ xs →
    ∃ y ∈ ys, R x y
  | _, _, .cons r rest, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self,r⟩
    · obtain ⟨y,my,ry⟩ := paired rest m
      exact ⟨y,List.mem_cons_of_mem _ my,ry⟩

theorem found (linked : FrameSection.Linked σ) (boxes : FrameTrack.Boxes σ) (collects : FramePlan.Collects σ)
    {policy : bald_eh_frame.bald_eh_frame_policy.Policy}
    {files : Slice bald_input_types.ObjectFile} {resolution : bald_resolve_types.Resolution}
    {placements : Slice (Slice bald_layout_placement.Placement)} {link : List ByteArray} {kept : Nat → Bool}
    {id : Part → _root_.bald_eh_frame_collect.bald_input_types.InputSectionId} {p : Part} {at_ : InputSectionId}
    (read : Read (σ := σ) files resolution placements link kept id p at_) {rs : List Frames.Record} (ok_ : FrameReads.Gave link p rs) :
    (FrameOutput.There (σ := σ) files at_ ∧ (FrameOutput.Ends (σ := σ) files at_ → FrameReads.Ended link p)) ∧
      ∃ x, Finds (σ := σ) FrameTrack.Counts (policy.header && !policy.lld) files resolution placements policy at_ x ∧ FrameRecords.Parsed link kept id key p x := by
  rcases ok_ with ok_ | ⟨ended,_⟩
  rotate_left
  · obtain ⟨b,f,s,file_,info,section_,size,_,none_,zeros⟩ := show FrameReads.Ended link p from ended
    obtain ⟨obj,placed,data,relas,file,rs',home,head,reads,_,_,head_,sound,rfl,holds,_,_,rows,all⟩ := read.opened b f s file_ info section_
    rw [none_] at rows
    obtain rfl : rs' = [] := by cases rs' with | nil => rfl | cons _ _ => cases rows
    refine ⟨⟨⟨obj,head,data,reads.file,head_,reads.bytes⟩,fun _ => ended⟩,_,FrameEnded.finds_mark linked reads sound.table (mark holds size zeros) _ policy (fun header => ?_) key,?_,
      read.same.symm,rfl,rfl,rfl,by simp⟩
    · simp only [Bool.and_eq_true,Bool.not_eq_true'] at header
      exact FrameTrack.tracks boxes collects reads sound header.2 (by simp) all
    · intro b' f' s' file' info' section'
      obtain rfl := Option.some.inj (file_.symm.trans file')
      obtain rfl := Except.ok.inj (info.symm.trans info')
      obtain rfl := Option.some.inj (section_.symm.trans section')
      rw [none_]; rfl
  obtain ⟨b,f,s,file_,info,section_,valid,same⟩ := FrameReads.reads ok_
  obtain ⟨obj,placed,data,relas,file,rs',home,head,reads,wide,little,head_,sound,rfl,holds,big,locals,rows,all⟩ := read.opened b f s file_ info section_
  have first := lead holds big valid
  have tracks (header : (policy.header && !policy.lld) = true) := by
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at header
    refine FrameTrack.tracks boxes collects reads sound header.2 (fun r mem => ?_) all
    obtain ⟨offset,mem,_,symbol,_⟩ := paired rows (List.mem_map_of_mem mem)
    obtain ⟨sym,at_,kind⟩ := section_symbols (Bool.and_eq_true _ _ ▸ valid).2 offset mem
    rw [show r.r_info.val/2^32 = _ from symbol]
    exact (locals _ sym at_ kind).1
  obtain ⟨is,told,finds⟩ := FrameWholeLink.finds linked reads wide little sound holds big (fun sect => !kept (sect+LinkIndex.stride*(p.block.id/LinkIndex.stride))) locals rows valid _ policy tracks
  have small : ∀ i ∈ is, i.stop.val < 2^32 := by
    intro i m
    obtain ⟨n,lt,rfl⟩ := List.getElem_of_mem m
    have all := List.forall₂_iff_get.mp (same _ is told)
    have := (all.2 n lt (all.1 ▸ lt)).inside
    simp only [List.get_eq_getElem] at this
    omega
  refine ⟨⟨⟨obj,head,data,reads.file,head_,reads.bytes⟩,?_⟩,_,finds,?_,read.same.symm,same_key first,rfl,rfl,small⟩
  · rintro ⟨obj',data',file',bytes',zero⟩
    exfalso
    obtain rfl : obj = obj' := by simpa using reads.file.symm.trans file'
    obtain rfl : data = data' := by simpa using reads.bytes.symm.trans bytes'
    have : ((data.val.take 24).map (·.val)).take 4 = [0,0,0,0] := by
      rw [← List.map_take,List.take_take]; simp [zero]
    rw [first] at this
    simp [Cfi.cie] at this
  · intro b' f' s' file' info' section'
    obtain rfl := Option.some.inj (file_.symm.trans file')
    obtain rfl := Except.ok.inj (info.symm.trans info')
    obtain rfl := Option.some.inj (section_.symm.trans section')
    exact told

theorem all_found (linked : FrameSection.Linked σ) (boxes : FrameTrack.Boxes σ) (collects : FramePlan.Collects σ)
    {policy : bald_eh_frame.bald_eh_frame_policy.Policy}
    {files : Slice bald_input_types.ObjectFile} {resolution : bald_resolve_types.Resolution}
    {placements : Slice (Slice bald_layout_placement.Placement)} {link : List ByteArray} {kept : Nat → Bool}
    {id : Part → _root_.bald_eh_frame_collect.bald_input_types.InputSectionId} :
    ∀ {ps : List Part} {ats : List InputSectionId} {rss : List (List Frames.Record)}, List.Forall₂ (FrameReads.Gave link) ps rss →
      List.Forall₂ (Read (σ := σ) files resolution placements link kept id) ps ats →
      (∀ s ∈ ats, FrameOutput.There (σ := σ) files s ∧ (FrameOutput.Ends (σ := σ) files s → ∃ p ∈ ps, FrameReads.Ended link p)) ∧ ∃ xs, List.Forall₂ (Finds (σ := σ) FrameTrack.Counts (policy.header && !policy.lld) files resolution placements policy) ats xs ∧
        List.Forall₂ (FrameRecords.Parsed link kept id key) ps xs
  | [], _, _, _, .nil => ⟨by simp,[],.nil,.nil⟩
  | p :: ps, at_ :: ats, _, .cons first rest, .cons one more => by
    obtain ⟨starts,x,a,b⟩ := found linked boxes collects one first
    obtain ⟨starts',xs,as_,bs⟩ := all_found linked boxes collects rest more
    exact ⟨List.forall_mem_cons.mpr ⟨⟨starts.1,fun e => ⟨p,by simp,starts.2 e⟩⟩,fun s m => ⟨(starts' s m).1,fun e =>
      ((starts' s m).2 e).imp fun _ h => h.imp_left (List.mem_cons_of_mem _)⟩⟩,x :: xs,.cons a as_,.cons b bs⟩

/-- **`collect_with_policy` returns the records of the reference**: one CIE and then each record whose code the
link keeps, in order and without gaps, and nothing if there is none. Then only an end mark in the inputs gives the section a size. -/
theorem reference_records (sections_ : FrameSection.Linked σ) (outputs : FrameOutput.Linked σ)
    (nothing : bald_eh_frame.bald_eh_frame_collect.Found.Insts.CoreDefaultDefault.default (σ := σ) = ok ⟨false,false,false,false,false⟩)
    (serial : FrameWholeLink.Serial σ) (parallel : FrameWholeLink.Parallel σ) (par : bald_par.Par) (d : bald_args_diagnostics.Diagnostics) (files : Slice bald_input_types.ObjectFile)
    (resolution : bald_resolve_types.Resolution) (placements : Slice (Slice bald_layout_placement.Placement)) (p : bald_eh_frame.bald_eh_frame_policy.Policy)
    (boxes : FrameTrack.Boxes σ) (collects : FramePlan.Collects σ)
    {sections : alloc.vec.Vec InputSectionId} (inputs : input_sections (σ := σ) par placements = ok sections)
    {link : List ByteArray} {kept : Nat → Bool} {id : Part → _root_.bald_eh_frame_collect.bald_input_types.InputSectionId}
    {ps : List Part} {rss : List (List Frames.Record)} (read : List.Forall₂ (FrameReads.Gave link) ps rss)
    (same : List.Forall₂ (Read (σ := σ) files resolution placements link kept id) ps sections.val)
    (few : ps.length + rss.flatten.length < 4294967295) (room : ps.length < Std.Usize.max)
    (l : LinkPlan.Layout) :
    ∃ eh, collect_with_policy (σ := σ) par d files resolution placements p = ok (.Ok eh) ∧
      let rs := rss.flatten.filter fun r => kept r.code
      if rs = [] then eh.frags.val = [] ∧ (eh.size.val = 0 ∨ eh.size.val = 4 ∧ ∃ p ∈ ps, FrameReads.Ended link p) ∧ (eh.table ≠ .Omit → eh.fde_count.val = 0)
      else ∃ fs, eh.frags.val = fs.map frag ∧ List.Forall₂ (FrameRecords.Shown link ps kept id l) fs (FrameImage.spots 0 (FrameRecords.pieces l rs)) ∧
        eh.size.val = ((FrameRecords.pieces l rs).map FrameImage.Piece.size).sum + 4 ∧ (eh.table ≠ .Omit → eh.fde_count.val = rs.length) := by
  obtain ⟨starts,xs,finds,parsed⟩ := all_found sections_ boxes collects read same
  have small : count xs < 4294967295 := by
    have live := (FrameRecords.comes read parsed).length_eq
    have upto : (rss.flatten.filter fun r => kept r.code).length ≤ rss.flatten.length := List.length_filter_le _ _
    have parts := parsed.length_eq
    have : ∀ xs : List (FrameSerial.Input CieKey), count xs ≤ xs.length + (xs.flatMap FrameSerial.Input.live).length := by
      intro xs
      induction xs with
      | nil => simp [count]
      | cons x xs ih =>
        simp only [count,List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,List.length_append] at ih ⊢
        have : (FrameSerial.Input.live x).length = x.kept.length := by simp [FrameSerial.Input.live]
        split <;> omega
    have := this xs
    omega
  obtain ⟨eh,by_,run,made,frags,sized,number⟩ :=
    FrameWholeLink.whole_link outputs nothing serial parallel par d files resolution placements p (fun _ => FrameTrack.ends boxes collects) inputs (fun s m => (starts s m).1) finds small (by rw [← same.length_eq]; exact room)
  refine ⟨eh,run,?_⟩
  have is := FrameRecords.gathered (σ := FrameParsed.Shipped) read parsed made l
  intro rs
  rw [frags]
  dsimp only at is
  split at is <;> rename_i h
  · rw [ite_eq_left h]
    refine ⟨by rw [is.1]; rfl,?_,fun t => (number t).symm ▸ is.2.2⟩
    rcases sized with same | ⟨_,four,s,m,ends⟩
    · exact .inl (same ▸ is.2.1)
    · exact .inr ⟨four,(starts s m).2 ends⟩
  · rw [ite_eq_right h]
    refine ⟨_,rfl,is.1,?_,fun t => (number t).symm ▸ is.2.2⟩
    rcases sized with same | ⟨zero,_⟩
    · rw [same]; exact is.2.1
    · have := is.2.1; omega

#print axioms found
#print axioms all_found
#print axioms reference_records
end FrameCollected
