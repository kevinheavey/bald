import Straight
import ScanOn
import OutputPatch

/-! What the operations of a preview do to the bytes that were read from a range of the image. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_patch bald_output_patch.bald_output_patch_validate
set_option linter.unusedSimpArgs false
namespace PreviewBytes
variable {σ : Type} [Foreign σ]

abbrev Range := core.ops.range.Range Std.Usize
/-- The byte at each file offset. -/
abbrev Image := Nat → Option Std.U8

/-- `data` lies at `a`, up to `b`. -/
def copied (a b : Nat) (data : List Std.U8) (m : Image) : Image := fun j => if a ≤ j ∧ j < b then data[j - a]? else m j

/-- The bytes from `a` to `b` are zero. -/
def zeroed (a b : Nat) (m : Image) : Image := fun j => if a ≤ j ∧ j < b then some 0#u8 else m j

/-- `bytes` is what the range `r` of `m` holds. -/
def Views (r : Range) (m : Image) (bytes : List Std.U8) : Prop :=
  bytes.length = r.end.val - r.start.val ∧ ∀ j, r.start.val ≤ j → j < r.end.val → bytes[j - r.start.val]? = m j

theorem views_same {r : Range} {m m' : Image} {bytes : List Std.U8} (v : Views r m bytes)
    (h : ∀ j, r.start.val ≤ j → j < r.end.val → m j = m' j) : Views r m' bytes :=
  ⟨v.1,fun j a b => (v.2 j a b).trans (h j a b)⟩

private theorem overlap_exact (a b : Range) : ∃ s e : Std.Usize, s.val = max a.start.val b.start.val ∧ e.val = min a.end.val b.end.val ∧
    preview.overlap a b = ok (if s.val < e.val then some ⟨s,e⟩ else none) := by
  refine ⟨core.cmp.impls.OrdUsize.max a.start b.start,core.cmp.impls.OrdUsize.min a.end b.end,by simp,by simp,?_⟩
  unfold preview.overlap
  simp only [lift,bind_ok,core.bool.Bool.then_some,decide_eq_true_eq]
  rfl

private theorem set_at (l x : List Std.U8) (a : Nat) (fit : a + x.length ≤ l.length) (j : Nat) :
    (l.setSlice! a x)[j]? = if a ≤ j ∧ j < a + x.length then x[j - a]? else l[j]? := by
  have fits : min x.length (l.length - a) = x.length := by omega
  unfold List.setSlice!
  simp only [fits,List.take_length]
  have l1 : (l.take a).length = a := by simp; omega
  rw [List.append_assoc]
  by_cases h : j < a
  · rw [List.getElem?_append_left (by omega),ite_eq_right (by omega),List.getElem?_take_of_lt h]
  rw [List.getElem?_append_right (by omega),l1]
  by_cases h' : j < a + x.length
  · rw [List.getElem?_append_left (by omega),ite_eq_left (by omega)]
  · rw [List.getElem?_append_right (by omega),ite_eq_right (by omega),List.getElem?_drop]
    congr 1; omega

set_option maxHeartbeats 1000000 in
/-- The part of a contribution that a read can see is copied, and no other byte changes. -/
theorem overlay_exact (r o : Range) (bytes input : Slice Std.U8) (m : Image) (v : Views r m bytes.val) (le : o.start.val ≤ o.end.val)
    (inp : input.val.length = o.end.val - o.start.val) :
    ∃ out, preview.overlay r bytes o input = ok out ∧ Views r (copied o.start.val o.end.val input.val m) out.val := by
  obtain ⟨len,at_⟩ := v
  obtain ⟨s,e,iss,ise,run⟩ := overlap_exact r o
  unfold preview.overlay
  simp only [run,bind_ok]
  by_cases meet : s.val < e.val
  swap
  · simp only [meet,ite_false]
    refine ⟨bytes,rfl,len,fun j a b => ?_⟩
    rw [at_ j a b,copied,ite_eq_right (by omega)]
  simp only [meet,ite_true]
  obtain ⟨a,sub1,wsub1,isa⟩ := Straight.minusSize s r.start (by omega)
  obtain ⟨b,sub2,wsub2,isb⟩ := Straight.minusSize e r.start (by omega)
  obtain ⟨c,sub3,wsub3,isc⟩ := Straight.minusSize s o.start (by omega)
  obtain ⟨d,sub4,wsub4,isd⟩ := Straight.minusSize e o.start (by omega)
  obtain ⟨⟨part,back⟩,cut,_,lp,put⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a,b⟩ bytes
    (by change a.val ≤ b.val; omega) (by change b.val ≤ bytes.val.length; omega))
  obtain ⟨t,cut',tv,lt⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨c,d⟩ input
    (by change c.val ≤ d.val; omega) (by change d.val ≤ input.val.length; omega))
  have cut : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes ⟨a,b⟩ = ok (part,back) := cut
  have cut' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) input ⟨c,d⟩ = ok t := cut'
  have lp : part.val.length = b.val - a.val := lp
  have lt : t.val.length = d.val - c.val := lt
  have tv : t.val = input.val.slice c.val d.val := tv
  obtain ⟨u,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 part t
    (by change part.val.length = t.val.length; omega))
  subst same
  refine ⟨back u,by simp only [sub1,wsub1,sub2,wsub2,sub3,wsub3,sub4,wsub4,cut,cut',copy,bind_ok,uncurry,lift],?_,fun j x y => ?_⟩
  · rw [put u]; simpa using len
  · rw [put u,Slice.setSlice!_val]
    change (bytes.val.setSlice! a.val u.val)[_]? = _
    rw [set_at _ _ _ (by omega)]
    by_cases h : o.start.val ≤ j ∧ j < o.end.val
    · rw [ite_eq_left (by omega),copied,ite_eq_left h,tv]
      rw [List.slice,List.getElem?_take_of_lt (show j - r.start.val - a.val < d.val - c.val by omega),List.getElem?_drop]
      congr 1; clear cut cut' copy put run; omega
    · rw [ite_eq_right (by omega),copied,ite_eq_right h]
      exact at_ j x y

/-- The bytes that a field write stores. -/
def stored (w : ValidatedWrite) : List Std.U8 := w.bytes.val.take (w.output.end.val - w.output.start.val)

/-- A write of at most eight bytes. -/
def Short (w : ValidatedWrite) : Prop := w.output.start.val ≤ w.output.end.val ∧ w.output.end.val ≤ w.output.start.val + 8

theorem bytes_exact (w : ValidatedWrite) (short : Short w) :
    ∃ s, ValidatedWrite.impl.bytes w = ok s ∧ s.val = stored w ∧ s.val.length = w.output.end.val - w.output.start.val := by
  obtain ⟨le,top⟩ := short
  obtain ⟨n,sub,wsub,isn⟩ := Straight.minusSize w.output.end w.output.start le
  have eight : w.bytes.val.length = 8 := by simp
  have whole : w.bytes.to_slice.val = w.bytes.val := by simp [Array.to_slice]
  obtain ⟨s,cut,sv,sl⟩ := Straight.result (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ w.bytes.to_slice
    (by change n.val ≤ w.bytes.to_slice.val.length; rw [whole]; omega))
  refine ⟨s,?_,?_,?_⟩
  · unfold ValidatedWrite.impl.bytes ValidatedRange.len
    simp only [sub,wsub,bind_ok,lift]
    exact cut
  · rw [sv,whole,stored,← isn]; simp [List.slice]
  · rw [← isn]; exact sl

/-- The write itself, on the image. -/
theorem write_exact (map : Slice Std.U8) (w : ValidatedWrite) (short : Short w) (inside : w.output.end.val ≤ map.val.length) :
    ∃ out, apply_validated_write map w = ok out ∧ out.val.length = map.val.length ∧
      ∀ j, out.val[j]? = copied w.output.start.val w.output.end.val (stored w) (map.val[·]?) j := by
  obtain ⟨s,run,sv,sl⟩ := bytes_exact w short
  obtain ⟨⟨part,back⟩,cut,_,lp,put⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    ⟨w.output.start,w.output.end⟩ map short.1 inside)
  have cut : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) map ⟨w.output.start,w.output.end⟩ =
    ok (part,back) := cut
  have lp : part.val.length = w.output.end.val - w.output.start.val := lp
  obtain ⟨u,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 part s
    (by change part.val.length = s.val.length; omega))
  subst same
  refine ⟨back u,?_,by rw [put u]; simp,fun j => ?_⟩
  · unfold apply_validated_write ValidatedWrite.impl.output ValidatedRange.as_range
    simp only [bind_ok,cut,run,copy,uncurry]
  · rw [put u,Slice.setSlice!_val]
    change (map.val.setSlice! w.output.start.val u.val)[_]? = _
    have := short.1
    rw [set_at _ _ _ (by omega),copied,sv]
    have : (stored w).length = w.output.end.val - w.output.start.val := by rw [← sv]; exact sl
    by_cases h : w.output.start.val ≤ j ∧ j < w.output.end.val
    · rw [ite_eq_left (by omega),ite_eq_left h]
    · rw [ite_eq_right (by omega),ite_eq_right h]

/-- Writes, one after the other. -/
def written (ws : List ValidatedWrite) (m : Image) : Image :=
  ws.foldl (fun m w => copied w.output.start.val w.output.end.val (stored w) m) m

/-- Copies, one after the other. -/
def placed (cs : List ValidatedCopy) (m : Image) : Image :=
  cs.foldl (fun m c => copied c.output.start.val c.output.end.val c.input.val m) m

/-- A copy has as many input bytes as its output range. -/
def Even (c : ValidatedCopy) : Prop := c.output.start.val ≤ c.output.end.val ∧ c.input.val.length = c.output.end.val - c.output.start.val

private theorem again {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} (h : body x = ok (.cont y)) : loop body x = loop body y := by
  rw [loop.eq_def,h]
  simp only [bind_ok]

private theorem next {T : Type} (s : Slice T) (i : Nat) (lt : i < s.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some s.val[i],⟨s,i + 1⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next,lt]
  rfl

private theorem stop {T : Type} (s : Slice T) (i : Nat) (h : s.val.length ≤ i) :
    core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (none,⟨s,i⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next,show ¬ i < s.val.length by omega]

theorem writes_exact (r : Range) (ws : Slice ValidatedWrite) (short : ∀ w ∈ ws.val, Short w) (bytes : Slice Std.U8) (m : Image)
    (v : Views r m bytes.val) : ∃ out, preview.writes r bytes ws = ok out ∧ Views r (written ws.val m) out.val := by
  have go : ∀ (n i : Nat) (bytes : Slice Std.U8) (m : Image), i + n = ws.val.length → Views r m bytes.val →
      ∃ out, preview.writes_loop ⟨ws,i⟩ r bytes = ok out ∧ Views r (written (ws.val.drop i) m) out.val := by
    intro n
    induction n with
    | zero =>
      intro i bytes m at_ v
      refine ⟨bytes,?_,by rw [List.drop_eq_nil_of_le (by omega)]; exact v⟩
      rw [preview.writes_loop,loop.eq_def]
      simp only [preview.writes_loop.body,stop ws i (by omega),bind_ok,uncurry]
    | succ n ih =>
      intro i bytes m at_ v
      have lt : i < ws.val.length := by omega
      have ok_ := short _ (List.getElem_mem lt)
      obtain ⟨s,run,sv,sl⟩ := bytes_exact _ ok_
      obtain ⟨mid,step,v'⟩ := overlay_exact r ⟨ws.val[i].output.start,ws.val[i].output.end⟩ bytes s m v ok_.1 sl
      obtain ⟨out,rest,v''⟩ := ih (i + 1) mid _ (by omega) v'
      refine ⟨out,?_,?_⟩
      · rw [preview.writes_loop,again (y := (⟨ws,i + 1⟩,mid)) (by
          simp only [preview.writes_loop.body,next ws i lt,bind_ok,uncurry,ValidatedWrite.impl.output,ValidatedRange.as_range,run,step])]
        exact rest
      · rw [List.drop_eq_getElem_cons lt,written,List.foldl_cons,← sv]; exact v''
  obtain ⟨out,run,is⟩ := go ws.val.length 0 bytes m (by omega) v
  exact ⟨out,by simpa [preview.writes,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter] using run,
    by simpa using is⟩

theorem copies_exact (r : Range) (cs : Slice ValidatedCopy) (even : ∀ c ∈ cs.val, Even c) (bytes : Slice Std.U8) (m : Image)
    (v : Views r m bytes.val) : ∃ out, preview.copies r bytes cs = ok out ∧ Views r (placed cs.val m) out.val := by
  have go : ∀ (n i : Nat) (bytes : Slice Std.U8) (m : Image), i + n = cs.val.length → Views r m bytes.val →
      ∃ out, preview.copies_loop ⟨cs,i⟩ r bytes = ok out ∧ Views r (placed (cs.val.drop i) m) out.val := by
    intro n
    induction n with
    | zero =>
      intro i bytes m at_ v
      refine ⟨bytes,?_,by rw [List.drop_eq_nil_of_le (by omega)]; exact v⟩
      rw [preview.copies_loop,loop.eq_def]
      simp only [preview.copies_loop.body,stop cs i (by omega),bind_ok,uncurry]
    | succ n ih =>
      intro i bytes m at_ v
      have lt : i < cs.val.length := by omega
      have ok_ := even _ (List.getElem_mem lt)
      obtain ⟨mid,step,v'⟩ := overlay_exact r ⟨cs.val[i].output.start,cs.val[i].output.end⟩ bytes cs.val[i].input m v ok_.1 ok_.2
      obtain ⟨out,rest,v''⟩ := ih (i + 1) mid _ (by omega) v'
      refine ⟨out,?_,?_⟩
      · rw [preview.copies_loop,again (y := (⟨cs,i + 1⟩,mid)) (by
          simp only [preview.copies_loop.body,next cs i lt,bind_ok,uncurry,ValidatedCopy.impl.output,ValidatedCopy.impl.input,
            ValidatedRange.as_range,step])]
        exact rest
      · rw [List.drop_eq_getElem_cons lt,placed,List.foldl_cons]; exact v''
  obtain ⟨out,run,is⟩ := go cs.val.length 0 bytes m (by omega) v
  exact ⟨out,by simpa [preview.copies,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter] using run,
    by simpa using is⟩

/-- The range is empty or outside every executable section, so that no instructions fill it. -/
def Quiet (executable : List (Std.Usize × Std.Usize)) (a b : Nat) : Prop :=
  a < b → ∀ p ∈ executable, ¬ (p.1.val ≤ a ∧ b ≤ p.2.val)

/-- Slack outside executable sections is zero. -/
theorem fill_exact (self : preview.Preview) (r whole : Range) (bytes : Slice Std.U8) (m : Image) (v : Views r m bytes.val)
    (quiet : Quiet self.executable.val whole.start.val whole.end.val) :
    ∃ out, preview.Preview.fill self r bytes whole = ok (some (),out) ∧ Views r (zeroed whole.start.val whole.end.val m) out.val := by
  obtain ⟨len,at_⟩ := v
  obtain ⟨s,e,iss,ise,run⟩ := overlap_exact r whole
  unfold preview.Preview.fill
  simp only [run,bind_ok]
  by_cases meet : s.val < e.val
  swap
  · simp only [meet,ite_false]
    refine ⟨bytes,rfl,len,fun j a b => ?_⟩
    rw [at_ j a b,zeroed,ite_eq_right (by omega)]
  simp only [meet,ite_true]
  obtain ⟨a,sub1,wsub1,isa⟩ := Straight.minusSize s r.start (by omega)
  obtain ⟨b,sub2,wsub2,isb⟩ := Straight.minusSize e r.start (by omega)
  have fits : a ≤ b ∧ b ≤ bytes.length := ⟨by change a.val ≤ b.val; omega,by change b.val ≤ bytes.val.length; omega⟩
  obtain ⟨part,back,cut,lp,put⟩ : ∃ part back, core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes ⟨a,b⟩ =
      ok (some part,back) ∧ part.val.length = b.val - a.val ∧
      ∀ u : Slice Std.U8, u.val.length = b.val - a.val → (back (some u)).val = bytes.val.setSlice! a.val u.val := by
    refine ⟨_,_,ite_eq_left fits,by have := fits.2; have : b.val ≤ bytes.val.length := this; simp [List.slice]; omega,?_⟩
    intro u hu
    have : u.length = b.val - a.val := hu
    simp [this]
  obtain ⟨j,scan⟩ := ScanOn.any preview.Preview.fill.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairUsizeUsizeBool (whole.start,whole.end)
    (fun p => decide (p.1.val ≤ whole.start.val ∧ whole.end.val ≤ p.2.val)) (alloc.vec.Vec.deref self.executable) (by
      intro p _
      obtain ⟨x,y⟩ := p
      by_cases h : x.val ≤ whole.start.val
      · have h' : x ≤ whole.start := h
        change (if x ≤ whole.start then _ else _) = _
        rw [ite_eq_left h']; simp [h]
      · have h' : ¬ x ≤ whole.start := h
        change (if x ≤ whole.start then _ else _) = _
        rw [ite_eq_right h']; simp [h])
  have no : (alloc.vec.Vec.deref self.executable).val.any (fun p => decide (p.1.val ≤ whole.start.val ∧ whole.end.val ≤ p.2.val)) = false := by
    rw [List.any_eq_false]
    intro p hp
    have hp : p ∈ self.executable.val := by simpa [alloc.vec.Vec.deref] using hp
    simpa using quiet (by omega) p hp
  rw [no] at scan
  obtain ⟨u,clear,_,are⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 part 0#u8 (by simp))
  have are : u.val = List.replicate (b.val - a.val) 0#u8 := by rw [← lp]; exact are
  refine ⟨back (some u),?_,?_,fun j x y => ?_⟩
  · simp only [sub1,wsub1,sub2,wsub2,cut,bind_ok,uncurry,lift,core.option.Try.branch_mut,core.slice.Slice.iter,scan,Bool.false_eq_true,ite_false,clear]
  · rw [put u (by rw [are]; simp)]; simpa using len
  · have lu : u.val.length = b.val - a.val := by rw [are]; simp
    rw [put u lu,set_at _ _ _ (by omega)]
    by_cases h : whole.start.val ≤ j ∧ j < whole.end.val
    · rw [ite_eq_left (by omega),zeroed,ite_eq_left h,are,List.getElem?_replicate,ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega),zeroed,ite_eq_right h]
      exact at_ j x y

#print axioms overlay_exact
#print axioms write_exact
#print axioms fill_exact
end PreviewBytes
