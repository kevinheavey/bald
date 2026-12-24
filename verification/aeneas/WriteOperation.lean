import CopyWindow
import ScanOn

/-! **What one checked operation of a patch does to the old file.** It copies new bytes around windows, a list of parts, or a
whole section with its moved fields, and fills the room behind a section. No other byte changes. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_patch_windows bald_output_patch_windows.bald_output_patch_validate CopyWindow WindowGaps
set_option linter.unusedSimpArgs false
namespace WriteOperation
variable {σ : Type} [Foreign σ]

/-- The byte at each place of a file. -/
abbrev Image := Nat → Option Std.U8
abbrev Bytes := List Std.U8

/-- `data` lies at `a`, up to `b`. -/
def copied (a b : Nat) (data : Bytes) (m : Image) : Image := fun j => if a ≤ j ∧ j < b then data[j - a]? else m j

/-- `data` lies at `a`, up to `b`, except where windows keep the old bytes. -/
noncomputable def around (a b : Nat) (l : Windows) (data : Bytes) (m : Image) : Image :=
  fun j => open Classical in if a ≤ j ∧ j < b ∧ ¬ Inside l (j - a) then data[j - a]? else m j

/-- The bytes that a small write stores. -/
def stored (w : ValidatedWrite) : Bytes := w.bytes.val.take (w.output.end.val - w.output.start.val)
def written (ws : List ValidatedWrite) (m : Image) : Image := ws.foldl (fun m w => copied w.output.start.val w.output.end.val (stored w) m) m
def placed (cs : List ValidatedCopy) (m : Image) : Image := cs.foldl (fun m c => copied c.output.start.val c.output.end.val c.input.val m) m

/-- Byte `j` of the no-ops or traps from one place to another. -/
abbrev Filling := Nat → Nat → Nat → Std.U8

/-- The room lies in a section of code. -/
def Coded (sections : List (Std.Usize × Std.Usize)) (a b : Nat) : Prop := ∃ p ∈ sections, p.1.val ≤ a ∧ b ≤ p.2.val

/-- The room from `a` to `b` is filled, with instructions inside code and with zeros elsewhere. -/
noncomputable def filled (fill : Filling) (sections : List (Std.Usize × Std.Usize)) (a b : Nat) (m : Image) : Image := fun j =>
  open Classical in if a ≤ j ∧ j < b then some (if Coded sections a b then fill a b j else 0#u8) else m j

/-! ### What the checks of a plan leave true -/

/-- A small write: at most eight bytes, inside the file. -/
def Short (n : Nat) (w : ValidatedWrite) : Prop :=
  w.output.start.val ≤ w.output.end.val ∧ w.output.end.val ≤ w.output.start.val + 8 ∧ w.output.end.val ≤ n
/-- A copy has as many bytes as its range, inside the file. -/
def Even (n : Nat) (c : ValidatedCopy) : Prop :=
  c.output.start.val ≤ c.output.end.val ∧ c.input.val.length = c.output.end.val - c.output.start.val ∧ c.output.end.val ≤ n

/-- What an operation does. `l` are the windows of a copy around windows. -/
inductive Does (fill : Filling) (sections : List (Std.Usize × Std.Usize)) (n : Nat) (m : Image) : ValidatedPatchOperation (σ := σ) → Image → Prop
  | rewrites (r) : Does fill sections n m (.CodeRewrites r) m
  | window (p : ValidatedWindowPatch) (l : Windows) (shows : Shows p.windows l) (windows : Ordered (p.output.end.val - p.output.start.val) 0 l)
      (order : p.output.start.val ≤ p.output.end.val) (input : p.input.val.length = p.output.end.val - p.output.start.val)
      (inside : p.output.end.val ≤ n) (slot : p.slot.end.val ≤ n) :
      Does fill sections n m (.Window p) (filled fill sections p.output.end.val p.slot.end.val (around p.output.start.val p.output.end.val l p.input.val m))
  | gaps (p : ValidatedGapsPatch) (copies : ∀ c ∈ p.copies.val, Even n c) (slot : p.slot.end.val ≤ n) :
      Does fill sections n m (.Gaps p) (filled fill sections p.output.end.val p.slot.end.val (placed p.copies.val m))
  | field (w : ValidatedWrite) (short : Short n w) : Does fill sections n m (.FieldWrite w) (copied w.output.start.val w.output.end.val (stored w) m)
  | resize (p : ValidatedResizePatch) (order : p.output.start.val ≤ p.output.end.val) (input : p.input.val.length = p.output.end.val - p.output.start.val)
      (inside : p.output.end.val ≤ n) (slot : p.slot.end.val ≤ n) (writes : ∀ w ∈ p.writes.val, Short n w) :
      Does fill sections n m (.Resize p) (written p.writes.val (filled fill sections p.output.end.val p.slot.end.val
        (copied p.output.start.val p.output.end.val p.input.val m)))

/-- The file as a slice holds the bytes of `m`. -/
def Holds (n : Nat) (m : Image) (s : Slice Std.U8) : Prop := s.val.length = n ∧ ∀ j, s.val[j]? = m j

/-! ### The parts -/

private theorem set_at (l x : Bytes) (a : Nat) (fit : a + x.length ≤ l.length) (j : Nat) :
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

/-- A part of the file is borrowed and then given back with other bytes. -/
theorem borrowed {n : Nat} {m : Image} {map : Slice Std.U8} (h : Holds n m map) (a b : Std.Usize) (le : a.val ≤ b.val) (top : b.val ≤ n) :
    ∃ s back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) map ⟨a,b⟩ = ok (s,back) ∧
      s.val.length = b.val - a.val ∧ (∀ i, i < b.val - a.val → s.val[i]? = m (a.val + i)) ∧
      ∀ u : Slice Std.U8, u.val.length = b.val - a.val → Holds n (copied a.val b.val u.val m) (back u) := by
  obtain ⟨len,at_⟩ := h
  obtain ⟨⟨s,back⟩,cut,sv,sl,put⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a,b⟩ map le (by change b.val ≤ map.val.length; omega))
  have sl : s.val.length = b.val - a.val := sl
  have sv : s.val = map.val.slice a.val b.val := sv
  have len' : map.val.length = n := len
  refine ⟨s,back,cut,sl,fun i lt => ?_,fun u lu => ?_⟩
  · rw [sv,← at_,List.slice,List.getElem?_take_of_lt (by omega),List.getElem?_drop]
  · have lu : u.val.length = b.val - a.val := lu
    refine ⟨by rw [put u]; simpa using len,fun j => ?_⟩
    rw [put u,Slice.setSlice!_val]
    change (map.val.setSlice! a.val u.val)[j]? = _
    rw [set_at _ _ _ (by omega),copied,← at_]
    by_cases c : a.val ≤ j ∧ j < b.val
    · rw [ite_eq_left (by omega),ite_eq_left c]
    · rw [ite_eq_right (by omega),ite_eq_right c]

/-- A copy into the file, however many bytes it has. -/
theorem copy_exact {n : Nat} {m : Image} {map : Slice Std.U8} (h : Holds n m map) (r : ValidatedRange) (data : Slice Std.U8)
    (le : r.start.val ≤ r.end.val) (top : r.end.val ≤ n) (size : data.val.length = r.end.val - r.start.val) :
    ∃ s back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) map ⟨r.start,r.end⟩ = ok (s,back) ∧
      bald_output_bytes.copy_streaming s data = ok data ∧ Holds n (copied r.start.val r.end.val data.val m) (back data) := by
  obtain ⟨s,back,cut,sl,_,put⟩ := borrowed h r.start r.end le top
  refine ⟨s,back,cut,?_,put data size⟩
  unfold bald_output_bytes.copy_streaming
  exact ite_eq_left (show s.val.length = data.val.length by omega)

/-- A small write stores the first bytes of its value. -/
theorem write_exact {n : Nat} {m : Image} {map : Slice Std.U8} (h : Holds n m map) (w : ValidatedWrite) (short : Short n w) :
    ∃ out, apply_validated_write map w = ok out ∧ Holds n (copied w.output.start.val w.output.end.val (stored w) m) out := by
  obtain ⟨le,eight,top⟩ := short
  obtain ⟨k,sub,wsub,isk⟩ := Straight.minusSize w.output.end w.output.start le
  have whole : w.bytes.to_slice.val = w.bytes.val := by simp [Array.to_slice]
  have all : w.bytes.val.length = 8 := by simp
  obtain ⟨t,cut',tv,tl⟩ := Straight.result (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨k⟩ w.bytes.to_slice
    (by change k.val ≤ w.bytes.to_slice.val.length; rw [whole]; omega))
  have tv : t.val = stored w := by rw [tv,whole,stored,← isk]; simp [List.slice]
  have tl : t.val.length = w.output.end.val - w.output.start.val := by rw [← isk]; exact tl
  have bytes : ValidatedWrite.impl.bytes w = ok t := by
    unfold ValidatedWrite.impl.bytes ValidatedRange.len
    simp only [sub,wsub,bind_ok,lift]
    exact cut'
  obtain ⟨s,back,cut,sl,_,put⟩ := borrowed h w.output.start w.output.end le top
  obtain ⟨u,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s t (by change s.val.length = t.val.length; omega))
  subst same
  refine ⟨back u,?_,by rw [← tv]; exact put u tl⟩
  unfold apply_validated_write ValidatedWrite.impl.output ValidatedRange.as_range
  simp only [bind_ok,cut,bytes,copy,uncurry]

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

theorem writes_exact {n : Nat} (ws : Slice ValidatedWrite) (short : ∀ w ∈ ws.val, Short n w) :
    ∀ (k i : Nat) (map : Slice Std.U8) (m : Image), i + k = ws.val.length → Holds n m map →
      ∃ out, write_operation_loop1 ⟨ws,i⟩ map = ok out ∧ Holds n (written (ws.val.drop i) m) out := by
  intro k
  induction k with
  | zero =>
    intro i map m at_ h
    refine ⟨map,?_,by rw [List.drop_eq_nil_of_le (by omega)]; exact h⟩
    rw [write_operation_loop1,loop.eq_def]
    simp only [write_operation_loop1.body,stop ws i (by omega),bind_ok,uncurry]
  | succ k ih =>
    intro i map m at_ h
    have lt : i < ws.val.length := by omega
    obtain ⟨mid,step,h'⟩ := write_exact h _ (short _ (List.getElem_mem lt))
    obtain ⟨out,rest,h''⟩ := ih (i + 1) mid _ (by omega) h'
    refine ⟨out,?_,by rw [List.drop_eq_getElem_cons lt,written,List.foldl_cons]; exact h''⟩
    rw [write_operation_loop1,again (y := (⟨ws,i + 1⟩,mid)) (by simp only [write_operation_loop1.body,next ws i lt,bind_ok,uncurry,step])]
    exact rest

theorem copies_exact {n : Nat} (cs : Slice ValidatedCopy) (even : ∀ c ∈ cs.val, Even n c) :
    ∀ (k i : Nat) (map : Slice Std.U8) (m : Image), i + k = cs.val.length → Holds n m map →
      ∃ out, write_operation_loop0 ⟨cs,i⟩ map = ok out ∧ Holds n (placed (cs.val.drop i) m) out := by
  intro k
  induction k with
  | zero =>
    intro i map m at_ h
    refine ⟨map,?_,by rw [List.drop_eq_nil_of_le (by omega)]; exact h⟩
    rw [write_operation_loop0,loop.eq_def]
    simp only [write_operation_loop0.body,stop cs i (by omega),bind_ok,uncurry]
  | succ k ih =>
    intro i map m at_ h
    have lt : i < cs.val.length := by omega
    obtain ⟨le,size,top⟩ := even _ (List.getElem_mem lt)
    obtain ⟨s,back,cut,copy,h'⟩ := copy_exact h cs.val[i].output cs.val[i].input le top size
    obtain ⟨out,rest,h''⟩ := ih (i + 1) _ _ (by omega) h'
    refine ⟨out,?_,by rw [List.drop_eq_getElem_cons lt,placed,List.foldl_cons]; exact h''⟩
    rw [write_operation_loop0,again (y := (⟨cs,i + 1⟩,back cs.val[i].input)) (by
      simp only [write_operation_loop0.body,next cs i lt,bind_ok,uncurry,ValidatedCopy.impl.output,ValidatedCopy.impl.input,
        ValidatedRange.as_range,cut,copy])]
    exact rest

variable [ForeignCalls σ]

/-- The filler for the target writes this, whatever the room held. `CodeFill` proves it for x86-64. -/
def Fills (slack : Slack) (fill : Filling) : Prop :=
  ∀ (room : Slice Std.U8) (at_ : Std.U64), ∃ out : Slice Std.U8,
    bald_elf_code_fill.code_fill_for slack.arch slack.lld room at_ = ok out ∧ out.val.length = room.val.length ∧
      ∀ i, i < room.val.length → out.val[i]? = some (fill at_.val (at_.val + room.val.length) (at_.val + i))

theorem refill_exact {n : Nat} {m : Image} {map : Slice Std.U8} (h : Holds n m map) (slack : Slack) (fill : Filling)
    (fills : Fills slack fill) (a b : Std.Usize) (top : b.val ≤ n) :
    ∃ out, Slack.refill slack map a b = ok out ∧ Holds n (filled fill slack.exec_ranges.val a.val b.val m) out := by
  classical
  unfold Slack.refill
  by_cases none_ : b.val ≤ a.val
  · refine ⟨map,ite_eq_left (show b ≤ a from none_),h.1,fun j => ?_⟩
    rw [h.2,filled,ite_eq_right (by omega)]
  rw [ite_eq_right (show ¬ b ≤ a from none_)]
  obtain ⟨j,scan⟩ := ScanOn.any Slack.refill.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairUsizeUsizeBool (a,b)
    (fun p => decide (p.1.val ≤ a.val ∧ b.val ≤ p.2.val)) slack.exec_ranges (by
      intro p _
      obtain ⟨x,y⟩ := p
      by_cases h : x.val ≤ a.val
      · change (if a ≥ x then _ else _) = _
        rw [ite_eq_left (show a ≥ x from h)]; simp [h]
      · change (if a ≥ x then _ else _) = _
        rw [ite_eq_right (show ¬ a ≥ x from h)]; simp [h])
  obtain ⟨s,back,cut,sl,_,put⟩ := borrowed h a b (by omega) top
  have wide : (UScalar.cast .U64 a).val = a.val := by
    have := a.hmax
    rw [UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt ?_
    rcases System.Platform.numBits_eq with h | h <;> simp_all; omega
  by_cases code : Coded slack.exec_ranges.val a.val b.val
  · have yes : slack.exec_ranges.val.any (fun p => decide (p.1.val ≤ a.val ∧ b.val ≤ p.2.val)) = true := by
      obtain ⟨p,mem,h⟩ := code
      exact List.any_eq_true.mpr ⟨p,mem,by simpa using h⟩
    rw [yes] at scan
    obtain ⟨u,run,ul,are⟩ := fills s (UScalar.cast .U64 a)
    refine ⟨back u,?_,(put u (by omega)).1,fun j => ?_⟩
    · simp only [core.slice.Slice.iter,scan,bind_ok,uncurry,ite_true,cut,lift,run]
    · rw [(put u (by omega)).2,copied,filled]
      by_cases c : a.val ≤ j ∧ j < b.val
      · rw [ite_eq_left c,ite_eq_left c,ite_eq_left code,are _ (by omega),wide]
        congr 2 <;> omega
      · rw [ite_eq_right c,ite_eq_right c]
  · have no : slack.exec_ranges.val.any (fun p => decide (p.1.val ≤ a.val ∧ b.val ≤ p.2.val)) = false := by
      rw [List.any_eq_false]
      intro p mem
      simpa using fun x y => code ⟨p,mem,x,y⟩
    rw [no] at scan
    obtain ⟨u,clear,_,are⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8 (by simp))
    have are : u.val = List.replicate (b.val - a.val) 0#u8 := by rw [← sl]; exact are
    have ul : u.val.length = b.val - a.val := by rw [are]; simp
    refine ⟨back u,?_,(put u ul).1,fun j => ?_⟩
    · simp only [core.slice.Slice.iter,scan,bind_ok,uncurry,Bool.false_eq_true,ite_false,cut,clear]
    · rw [(put u ul).2,copied,filled]
      by_cases c : a.val ≤ j ∧ j < b.val
      · rw [ite_eq_left c,ite_eq_left c,ite_eq_right code,are,List.getElem?_replicate,ite_eq_left (by omega)]
      · rw [ite_eq_right c,ite_eq_right c]

/-- **`write_operation` does what `Does` says**, on any file and for any operation that passed the checks. -/
theorem operation_exact {n : Nat} {m m' : Image} {map : Slice Std.U8} (h : Holds n m map) (slack : Slack) (fill : Filling)
    (fills : Fills slack fill) (op : ValidatedPatchOperation) (does : Does fill slack.exec_ranges.val n m op m') :
    ∃ out, write_operation map op slack = ok out ∧ Holds n m' out := by
  cases does with
  | rewrites r => exact ⟨map,rfl,h⟩
  | window p l shows windows order input inside slot =>
    obtain ⟨s,back,cut,sl,old,put⟩ := borrowed h p.output.start p.output.end order inside
    obtain ⟨o,run,ol,is⟩ := copy_window_exact s p l shows (by rw [sl]; exact windows) (by omega) (by omega)
    have mid : Holds n (around p.output.start.val p.output.end.val l p.input.val m) (back o) := by
      obtain ⟨len,at_⟩ := put o (by omega)
      refine ⟨len,fun j => ?_⟩
      rw [at_,copied,around]
      by_cases c : p.output.start.val ≤ j ∧ j < p.output.end.val
      · rw [ite_eq_left c]
        rcases is (j - p.output.start.val) with ⟨w,e⟩ | ⟨w,e⟩
        · rw [e,old _ (by omega),ite_eq_right (fun x => x.2.2 w)]; congr 1; omega
        · rw [e,ite_eq_left ⟨c.1,c.2,w⟩]
      · rw [ite_eq_right c,ite_eq_right (fun x => c ⟨x.1,x.2.1⟩)]
    obtain ⟨out,last,is⟩ := refill_exact mid slack fill fills p.output.end p.slot.end slot
    refine ⟨out,?_,is⟩
    simp only [write_operation,ValidatedWindowPatch.impl.output,ValidatedWindowPatch.impl.slot,ValidatedRange.as_range,ValidatedRange.impl.end,bind_ok,uncurry,cut,run,last]
  | gaps p copies slot =>
    obtain ⟨mid,run,h'⟩ := copies_exact (alloc.vec.Vec.deref p.copies) (by simpa [alloc.vec.Vec.deref] using copies) p.copies.val.length 0 map m (by simp [alloc.vec.Vec.deref]) h
    obtain ⟨out,last,is⟩ := refill_exact (by simpa [alloc.vec.Vec.deref] using h') slack fill fills p.output.end p.slot.end slot
    refine ⟨out,?_,is⟩
    simp only [write_operation,ValidatedGapsPatch.impl.copies,ValidatedGapsPatch.impl.output,ValidatedGapsPatch.impl.slot,ValidatedRange.impl.end,bind_ok,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,run,last]
  | field w short => exact write_exact h w short
  | resize p order input inside slot writes =>
    obtain ⟨s,back,cut,copy,h1⟩ := copy_exact h p.output p.input order inside input
    obtain ⟨mid,refill,h2⟩ := refill_exact h1 slack fill fills p.output.end p.slot.end slot
    obtain ⟨out,run,is⟩ := writes_exact (alloc.vec.Vec.deref p.writes) (by simpa [alloc.vec.Vec.deref] using writes) p.writes.val.length 0 mid _ (by simp [alloc.vec.Vec.deref]) h2
    refine ⟨out,?_,by simpa [alloc.vec.Vec.deref] using is⟩
    simp only [write_operation,ValidatedResizePatch.impl.output,ValidatedResizePatch.impl.input,ValidatedResizePatch.impl.slot,ValidatedResizePatch.impl.writes,
      ValidatedRange.as_range,ValidatedRange.impl.end,bind_ok,uncurry,cut,copy,refill,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,run]

#print axioms write_exact
#print axioms operation_exact

end WriteOperation
