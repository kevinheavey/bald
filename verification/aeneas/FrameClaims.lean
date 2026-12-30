import BaldStages
import FrameApart
import FrameCovers
import FrameIndexed
import FrameLoaded
import FrameTouches

/-! Stage 88 as a whole. `Supplied` lists what is still assumed: which records the collector passes on, and that the writer,
which holds borrows of all inputs, stores what the translated functions return. -/
open Aeneas Aeneas.Std Result
open bald_output_apply_types BaldStage LinkReference LinkReference.Frames Relr.Elf
open FrameImage FrameIndexed
open LinkObjects (Unwind.Row)
namespace FrameClaims
variable {σ : Type} [Foreign σ]

/-- A signed 32-bit distance that the writer stores, from `base` to `dest`. -/
structure Distance where
  dest : Nat
  base : Nat

def Distance.Fits (r : Distance) : Prop := ∃ w, Frames.relative r.dest r.base = .ok w

/-- The distances in the records `ps` at address `frames`, and in their index at `hdr`. -/
def needed (frames hdr : Nat) (ps : List Piece) : List Distance :=
  ⟨frames,hdr+4⟩ :: (pieceRows frames (spots 0 ps)).flatMap fun r => [⟨r.span.start,r.fde+8⟩,⟨r.span.start,hdr⟩,⟨r.fde,hdr⟩]

/-- The collector keeps these records for the functions `x.records` of the program. `o` and `e` are the output sections for
them and for their index. -/
structure Records (x : Audit.Input) (l : LinkPlan.Layout) (o e : bald_layout_merge_types.OutputSection) (ps : List Piece) : Prop where
  regular : Regular false ps
  starts : ∃ c rest, ps = .cie c :: rest
  cies : ∀ off c origin r, (off,Piece.fde c origin r) ∈ spots 0 ps → (origin,Piece.cie c) ∈ spots 0 ps ∧ origin ≤ off
  same : (x.records.map (Audit.placed l)).Perm ((owned ps).map (·.2))
  loaded : o.flags.val &&& 2 ≠ 0 ∧ e.flags.val &&& 2 ≠ 0
  room : (ps.map Piece.size).sum+4 ≤ o.size.val
  short : (ps.map Piece.size).sum+4 < 2^32
  exact : e.size.val = 12+x.records.length*8

/-- The file has what the translated functions return for these records. -/
structure Stored (o e : bald_layout_merge_types.OutputSection) (ps : List Piece) (b : ByteArray) : Prop where
  body : ∃ out, FrameImage.Placed o.addr.val 0 ps out ∧ out.length = (ps.map Piece.size).sum ∧ Has b o.offset.val (out ++ [0#u8,0#u8,0#u8,0#u8])
  index : ∃ (par : bald_par.Par) (table : Slice (U64 × U64)) (count : U32) (out r : Slice U8),
    Sorted (pieceRows o.addr.val (spots 0 ps)) table.val ∧ count.val = table.val.length ∧ out.val.length = 12+8*table.val.length ∧
      bald_eh_frame_hdr.write false false par out e.addr o.addr table count = ok (.Ok (),r) ∧ r.val.length = e.size.val ∧
      Has b e.offset.val r.val

/-- What Bald's collector and writer do in one link. -/
structure Writer (s : Stages σ) (d : Demand) (p : BaldStage.Program σ) (o : Sections) (a : Addresses) (t : Target) (g : Plan) where
  distances : List Distance
  inside : ∀ r ∈ distances, FrameLoaded.Within a t g r.dest ∧ FrameLoaded.Within a t g r.base
  used : distances ≠ [] → d.index = true ∨ Equivalence.Unwinds d
  sound : ∀ old new, a.finish ≤ old.size → Fresh o a old → s.rewrite p o a old = some new →
    FrameTouches.Writes o a old new ∧ ∀ r ∈ distances, r.Fits
  /-- Nothing but a distance that is too large stops the writer. -/
  complete : ∀ old, a.finish ≤ old.size → old.size ≤ Std.Usize.max → (∀ r ∈ distances, r.Fits) → (s.rewrite p o a old).isSome
  /-- No function with an unwind record is in a section that Bald divides to merge its contents. -/
  solid : ∀ x, t.runtime = some x → d.index = true → ∀ r ∈ x.records, ∀ e ∈ g.entries, e.owner ≠ r.code
  records : ∀ x, t.runtime = some x → d.index = true → x.records ≠ [] →
    ∃ q, a.index = some q ∧ ∀ fr hd, Framed o a q fr hd t.job.options.sharedCode → ∃ ps, Records x (g.layout a t) fr hd ps ∧
      (∀ r ∈ needed fr.addr.val hd.addr.val ps, r ∈ distances) ∧
      ∀ old new, a.finish ≤ old.size → Fresh o a old → s.rewrite p o a old = some new → Stored fr hd ps new
  /-- Without live functions, the index has no entries or is not there. -/
  none : ∀ x, t.runtime = some x → d.index = true → x.records = [] →
    ∀ old new, a.finish ≤ old.size → Fresh o a old → s.rewrite p o a old = some new → ∀ b, Keeps (frameZone o a) new b → Table a b →
      Stripped.bounded b = true → b.size ≤ Relr.Mapping.limit → Nonempty (Audit.Indexed x (g.layout a t) b)

structure Supplied (s : Stages σ) : Prop where
  sizes : ∀ files args d xs raw m p, Understood s files args d xs raw m p → Linked files args → (s.unwind p).isSome
  writer : ∀ files args d xs raw m p sizes o a t g, Placed s files args d xs raw m p sizes o a t g → Nonempty (Writer s d p o a t g)

/-- Bytes of a stored section of stage 88 stay when the headers follow. -/
theorem kept {o : Sections} {a : Addresses} {new b : ByteArray} {k : Nat} {q : bald_layout_merge_types.OutputSection}
    (keeps : Keeps (frameZone o a) new b) (own : k ∈ o.frames) (at_ : a.outputs[k]? = some q) (stored : q.sh_type.val ≠ 8)
    (loaded : q.flags.val &&& 2 ≠ 0) {out : List U8} (fits : out.length ≤ q.size.val) (has : Has new q.offset.val out) :
    Has b q.offset.val out := by
  intro i y hy
  have lt := (List.getElem?_eq_some_iff.mp hy).1
  rw [← has i y hy]
  have := keeps.2 (q.offset.val+i) ⟨k,own,q,at_,stored,loaded,by omega,by omega⟩
  have value : ∀ (c : ByteArray) (n : Nat), Relr.Elf.bytes c n = (c.data[n]?.map UInt8.toNat).getD 0 := by
    intro c n
    unfold Relr.Elf.bytes
    by_cases h : n < c.size
    · rw [dite_eq_left_of_eq_true (eq_true h),Array.getElem?_eq_getElem h]; rfl
    · rw [dite_eq_right_of_eq_false (eq_false h),Array.getElem?_eq_none (Nat.not_lt.mp h)]; rfl
  rw [value,value,this]

set_option maxHeartbeats 2000000 in
/-- The index leads from each live function to its unwind program. -/
theorem index_holds {d : Demand} {raw : List ByteArray} {m : Match} {o : Sections} {a : Addresses} {t : Target} {g : Plan}
    (addressed : Addressed d raw m o a t g) {x : Audit.Input} {q : bald_layout_placement.Segment}
    {fr hd : bald_layout_merge_types.OutputSection} {ps : List Piece} (named : a.index = some q) (framed : Framed o a q fr hd x.job.options.sharedCode)
    (recs : Records x (g.layout a t) fr hd ps)
    (apart : (LinkReference.Frames.index (pieceRows fr.addr.val (spots 0 ps))).Pairwise LinkObjects.Unwind.Before) (fits : ∀ r ∈ needed fr.addr.val hd.addr.val ps, r.Fits) {new b : ByteArray}
    (stored : Stored fr hd ps new) (keeps : Keeps (frameZone o a) new b) (table : Table a b) (bounded : Stripped.bounded b = true)
    (room : a.finish ≤ b.size) (small : b.size ≤ Relr.Mapping.limit) : Nonempty (Audit.Indexed x (g.layout a t) b) := by
  obtain ⟨i,j,frames,ati,atj⟩ := framed.sections
  have near : ∀ r ∈ pieceRows fr.addr.val (spots 0 ps), Distance.Fits ⟨r.span.start,r.fde+8⟩ ∧ Distance.Fits ⟨r.span.start,hd.addr.val⟩ ∧
      Distance.Fits ⟨r.fde,hd.addr.val⟩ := fun r hr => by
    have mem : ∀ z ∈ [(⟨r.span.start,r.fde+8⟩ : Distance),⟨r.span.start,hd.addr.val⟩,⟨r.fde,hd.addr.val⟩], z.Fits :=
      fun z hz => fits z (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,hz⟩))
    exact ⟨mem _ (by simp),mem _ (by simp),mem _ (by simp)⟩
  have joined : Joined fr.addr.val (spots 0 ps) := by
    intro off c origin r h
    obtain ⟨c',le⟩ := recs.cies off c origin r h
    exact ⟨c',le,(near ⟨r.span,fr.addr.val+off⟩ (List.mem_filterMap.mpr ⟨_,h,rfl⟩)).1⟩
  have low : ∀ z ∈ [fr,hd], z.addr.val+z.size.val < 2^47 := by
    intro z hz
    obtain ⟨bits,_,h,hm,c⟩ := framed.kinds z hz
    have := (c.stored bits).1
    obtain ⟨k,mk,same,_⟩ := of_roles hm
    rw [← same] at this
    have ok := addressed.segments k mk
    have := ok.room; have := ok.low
    omega
  have low0 := low fr (by simp)
  have low1 := low hd (by simp)
  obtain ⟨body,wrote,length,has⟩ := stored.body
  have roomy := recs.room
  have short := recs.short
  obtain ⟨par,tab,count,out,r,sorted,counted,size,run,filled,hasHead⟩ := stored.index
  have exact_ := recs.exact
  have some_ : 24 ≤ fr.size.val := by
    obtain ⟨c,rest,rfl⟩ := recs.starts
    have := recs.regular.2.1
    subst this
    simp only [List.map_cons,List.sum_cons,FrameImage.Piece.size,LinkObjects.Cfi.cie,List.length_cons,List.length_nil] at roomy
    omega
  obtain ⟨h,rest,va,off,after,loaded⟩ := FrameLoaded.mapped addressed table room small bounded named framed (stop := body.length) exact_
    (by omega) some_
  obtain ⟨r',run',all⟩ := written par x (g.layout a t) fr.addr hd.addr fr.offset.val body ps wrote recs.regular recs.starts joined recs.same
    apart (by omega) (by omega) (by omega) (fits _ List.mem_cons_self) (fun r hr => (near r hr).2) tab count sorted counted out size
  obtain rfl : r = r' := by
    have := run.symm.trans run'
    simpa using this
  refine all b h rest va ?_ ?_ loaded after
  · exact kept keeps (by simp [frames]) ati (framed.kinds fr (by simp)).1 recs.loaded.1 (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) has
  · rw [off]
    exact kept keeps (by simp [frames]) atj (framed.kinds hd (by simp)).1 recs.loaded.2 (by omega) hasHead

/-- **Stage 88.** -/
theorem claim {s : Stages σ} (h : Supplied s) : UnwindClaim s where
  sound := by
    intro files args d xs raw m p sizes o a t g old new placed room fresh ran
    obtain ⟨w⟩ := h.writer _ _ _ _ _ _ _ _ _ _ _ _ placed
    obtain ⟨writes,fits⟩ := w.sound old new room fresh ran
    have touches := FrameTouches.touches writes
    refine ⟨touches,fun x runtime asked b keeps table bounded small => ?_⟩
    by_cases none_ : x.records = []
    · exact w.none x runtime asked none_ old new room fresh ran b keeps table bounded small
    · obtain ⟨q,named,each⟩ := w.records x runtime asked none_
      obtain ⟨fr,hd,framed⟩ := placed.addressed.framed q named
      obtain ⟨ps,recs,all,stored⟩ := each fr hd framed
      obtain ⟨job,code,one⟩ := FrameApart.linked placed.understood.asks placed.linked runtime placed.planned.knows.selects
      have clear := FrameApart.functions_apart placed.planned.arranged placed.planned.merged placed.addressed job code
        (w.solid x runtime asked) one
      have apart := FrameApart.sorted fr.addr.val (fun r hr => by obtain ⟨_,_,_,_,_,some_,_⟩ := code r hr; exact some_) clear recs.same
      exact index_holds placed.addressed named (job ▸ framed) recs apart (fun r hr => fits r (all r hr)) (stored old new room fresh ran) keeps table bounded
        (by rw [keeps.1,touches.1]; exact room) small
  covers := fun _ _ ok _ _ _ _ _ => FrameCovers.covers ok
  sizes := h.sizes
  complete := by
    intro files args d xs raw m p sizes o a t g old placed room most
    obtain ⟨w⟩ := h.writer _ _ _ _ _ _ _ _ _ _ _ _ placed
    by_cases wide : Equivalence.Wide d (g.whole t a.block)
    · exact .inr wide
    · refine .inl (w.complete old room most fun r hr => ?_)
      have used := w.used (List.ne_nil_of_mem hr)
      have small : Equivalence.room d (g.whole t a.block) < 2^31 := by
        by_contra big; exact wide ⟨used,by omega⟩
      obtain ⟨one,two⟩ := w.inside r hr
      exact FrameLoaded.reaches placed.addressed small one two

#print axioms index_holds
#print axioms claim
end FrameClaims
