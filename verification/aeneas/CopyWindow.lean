import Straight
import WindowGaps
import OutputPatchWindows

/-! Copying a contribution around its relocation windows: bytes in a window keep their old value, the others get the new one. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_patch_windows WindowGaps
namespace CopyWindow
set_option linter.unusedSimpArgs false

abbrev View := bald_output_patch_windows.bald_input_patch_spans.union.WindowView
def num (w : bald_output_patch_windows.bald_input_patch_spans.PatchWindow) : Nat × Nat := (w.start.val,w.end.val)

/-- The windows that a view gives, by index. -/
def Shows (v : View) (l : Windows) : Prop :=
  (∃ n, bald_output_patch_windows.bald_input_patch_spans.union.WindowView.len v = ok n ∧ n.val = l.length) ∧
  ∀ i : Std.Usize, ∃ o, bald_output_patch_windows.bald_input_patch_spans.union.WindowView.get v i = ok o ∧ o.map num = l[i.val]?

abbrev call := bald_output_patch_windows.bald_input_patch_spans.union.WindowView.iter.closure.Insts.CoreOpsFunctionFnMutTupleUsizePatchWindow

theorem gives {v : View} {l : Windows} (h : Shows v l) : Gives call v num l := by
  intro i x
  obtain ⟨o,run,is⟩ := h.2 i
  rw [List.getElem?_eq_getElem x] at is
  obtain ⟨w,rfl,e⟩ := Option.map_eq_some_iff.mp is
  exact ⟨w,(Straight.pass run _).trans (Straight.pass (x := w) rfl _),e⟩

/-- A view of listed windows shows them. -/
theorem explicit (s : Slice bald_output_patch_windows.bald_input_patch_spans.PatchWindow) : Shows (.Explicit s) (s.val.map num) := by
  refine ⟨⟨s.len,rfl,by simp⟩,fun i => ⟨s.val[i.val]?,?_,by simp⟩⟩
  unfold bald_output_patch_windows.bald_input_patch_spans.union.WindowView.get
  exact (Straight.pass (x := s.val[i.val]?) rfl _).trans rfl

/-- A gap of any length is copied. Eight bytes are moved at once. -/
theorem copy_gap_exact (output input : Slice Std.U8) (same : output.val.length = input.val.length) : copy_gap output input = ok input := by
  have lens : output.len = input.len := UScalar.eq_of_val_eq (by simpa using same)
  have slow : bald_output_bytes.copy_streaming output input = ok input := by
    unfold bald_output_bytes.copy_streaming; exact ite_eq_left same
  unfold copy_gap
  by_cases eight : output.len = 8#usize
  · have eight' : input.len = 8#usize := lens ▸ eight
    simp only [core.array.TryFromMutArraySlice.try_from,core.array.TryFromSharedArraySlice.try_from,dite_eq_left eight,dite_eq_left eight',bind_ok,uncurry]
    congr 1
    rw [ite_eq_left]
    · apply (Slice.eq_iff _ _).mpr; simp
    · have : output.val.length = 8 := by have := congrArg UScalar.val eight; simpa using this
      simp [← same,this]
  · have eight' : ¬ input.len = 8#usize := lens ▸ eight
    simp only [core.array.TryFromMutArraySlice.try_from,core.array.TryFromSharedArraySlice.try_from,dite_eq_right eight,dite_eq_right eight',bind_ok,uncurry]
    exact slow

/-- Overwriting `[a, b)` changes just those bytes. -/
theorem splice (old new : List Std.U8) (a b : Nat) (le : a ≤ b) (top : b ≤ old.length) (same : old.length = new.length) (j : Nat) :
    (old.setSlice! a (new.slice a b))[j]? = if a ≤ j ∧ j < b then new[j]? else old[j]? := by
  have n : min (new.slice a b).length (old.length - a) = b - a := by simp [List.slice]; omega
  unfold List.setSlice!
  simp only [n]
  have l1 : (old.take a).length = a := by simp; omega
  have l2 : ((new.slice a b).take (b - a)).length = b - a := by simp [List.slice]; omega
  rw [List.append_assoc]
  by_cases h : j < a
  · rw [List.getElem?_append_left (by omega),ite_eq_right (by omega),List.getElem?_take_of_lt h]
  rw [List.getElem?_append_right (by omega),l1]
  by_cases h' : j < b
  · rw [List.getElem?_append_left (by omega),ite_eq_left (by omega),List.getElem?_take_of_lt (by omega)]
    simp only [List.slice]
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop]; congr 1; omega
  · rw [List.getElem?_append_right (by omega),l2,ite_eq_right (by omega),List.getElem?_drop]; congr 1; omega

theorem put (output input : Slice Std.U8) (a b : Std.Usize) (le : a.val ≤ b.val) (top : b.val ≤ output.val.length)
    (same : output.val.length = input.val.length) :
    ∃ s back t, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) output ⟨a,b⟩ = ok (s,back) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) input ⟨a,b⟩ = ok t ∧ copy_gap s t = ok t ∧
      (back t).val.length = output.val.length ∧
      ∀ j, (back t).val[j]? = if a.val ≤ j ∧ j < b.val then input.val[j]? else output.val[j]? := by
  obtain ⟨⟨s,back⟩,cut,sv,sl,put⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a,b⟩ output le top)
  obtain ⟨t,cut',tv,tl⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a,b⟩ input le (by change b.val ≤ input.val.length; omega))
  have sl : s.val.length = b.val - a.val := sl
  have tl : t.val.length = b.val - a.val := tl
  have all : (back t).val = output.val.setSlice! a.val (input.val.slice a.val b.val) := by rw [put t]; simp [tv]
  refine ⟨s,back,t,cut,cut',copy_gap_exact _ _ (by omega),by rw [all]; simp,fun j => ?_⟩
  rw [all]; exact splice _ _ _ _ le top same j

abbrev windows := core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) call

theorem loop_exact (patch : bald_output_patch_windows.bald_output_patch_validate.ValidatedWindowPatch) (len : Nat)
    {it : core.iter.adapters.map.Map (core.ops.range.Range Std.Usize) View} {ws : List bald_output_patch_windows.bald_input_patch_spans.PatchWindow} (run : windows.Yields it ws)
    (at_ : Std.Usize) (output : Slice Std.U8) (order : Ordered len at_.val (ws.map num)) (out : output.val.length = len) (inp : patch.input.val.length = len) :
    ∃ (o : Slice Std.U8) (e : Std.Usize), copy_window_loop patch it output patch.output patch.windows patch.slot at_ = ok (o,e) ∧
      o.val.length = len ∧ e.val ≤ len ∧ at_.val ≤ e.val ∧ (∀ j, e.val ≤ j → ¬ Inside (ws.map num) j) ∧
      (∀ j, at_.val ≤ j → j < e.val → ¬ Inside (ws.map num) j → o.val[j]? = patch.input.val[j]?) ∧
      ∀ j, (j < at_.val ∨ e.val ≤ j ∨ Inside (ws.map num) j) → o.val[j]? = output.val[j]? := by
  induction run generalizing at_ output with
  | @nil it t stop =>
    refine ⟨output,at_,?_,out,order,le_refl _,fun _ _ h => by obtain ⟨_,m,_⟩ := h; simp at m,fun _ _ _ => by omega,fun _ _ => rfl⟩
    have body : copy_window_loop.body patch patch.output patch.windows patch.slot it output at_ = ok (done (output,at_)) := by
      unfold copy_window_loop.body
      exact (Straight.pass stop _).trans rfl
    rw [copy_window_loop,loop.eq_1]
    simp only [body,uncurry,bind_ok]
  | @cons it t v ws run _ ih =>
    obtain ⟨lo,hi,order⟩ := order
    have lo : at_.val ≤ v.start.val := lo
    have hi : v.start.val ≤ v.end.val := hi
    have top := ordered_le order
    have top : v.end.val ≤ len := top
    have split (k : Nat) : Inside ((v :: ws).map num) k ↔ (v.start.val ≤ k ∧ k < v.end.val) ∨ Inside (ws.map num) k := by simp [Inside,num]
    have later (k : Nat) (h : Inside (ws.map num) k) : v.end.val ≤ k := (inside_ge order h).1
    obtain ⟨mid,step,len',is⟩ : ∃ mid : Slice Std.U8, copy_window_loop.body patch patch.output patch.windows patch.slot it output at_ =
        ok (cont (t,mid,v.end)) ∧ mid.val.length = len ∧
        ∀ k, mid.val[k]? = if at_.val ≤ k ∧ k < v.start.val then patch.input.val[k]? else output.val[k]? := by
      unfold copy_window_loop.body
      by_cases c : at_.val < v.start.val
      · obtain ⟨s,back,u,cut,cut',copy,keep,is⟩ := put output patch.input at_ v.start lo (by omega) (by omega)
        refine ⟨back u,(Straight.pass run _).trans ?_,by omega,is⟩
        refine (ite_eq_left (show at_ < v.start from c)).trans ?_
        refine (Straight.pass (x := (s,back)) cut _).trans ?_
        refine (Straight.pass (x := patch.input) rfl _).trans ?_
        refine (Straight.pass cut' _).trans ?_
        exact (Straight.pass copy _).trans rfl
      · refine ⟨output,(Straight.pass run _).trans ?_,out,fun k => by rw [ite_eq_right (by omega)]⟩
        exact ite_eq_right (show ¬ at_ < v.start from c)
    obtain ⟨o,e,go,ol,el,past,rest_,new,old⟩ := ih v.end mid order len'
    refine ⟨o,e,?_,ol,el,by omega,fun k a h => ?_,fun k a b h => ?_,fun k h => ?_⟩
    · rw [← go,copy_window_loop,loop.eq_1]
      simp only [step,uncurry,bind_ok]
      rfl
    · rcases (split k).mp h with h | h
      · omega
      · exact rest_ k a h
    · rw [split k] at h
      by_cases c : v.end.val ≤ k
      · exact new k c b fun g => h (.inr g)
      · rw [old k (.inl (by omega)),is k,ite_eq_left (by omega)]
    · rw [split k] at h
      have : k < v.end.val ∨ e.val ≤ k ∨ Inside (ws.map num) k := by
        rcases h with h | h | h | h
        · left; omega
        · exact .inr (.inl h)
        · exact .inl h.2
        · exact .inr (.inr h)
      rw [old k this,is k,ite_eq_right]
      rcases h with h | h | h | h
      · omega
      · omega
      · omega
      · have := later k h; omega

/-- The output gets every input byte outside the windows and keeps the bytes in them. Nothing else changes. -/
theorem copy_window_exact (output : Slice Std.U8) (patch : bald_output_patch_windows.bald_output_patch_validate.ValidatedWindowPatch) (l : Windows)
    (shows : Shows patch.windows l) (order : Ordered output.val.length 0 l) (inp : patch.input.val.length = output.val.length)
    (placed : patch.output.start.val + output.val.length = patch.output.end.val) :
    ∃ o, copy_window output patch = ok o ∧ o.val.length = output.val.length ∧
      ∀ j, Inside l j ∧ o.val[j]? = output.val[j]? ∨ ¬ Inside l j ∧ o.val[j]? = patch.input.val[j]? := by
  obtain ⟨⟨n,len,all⟩,_⟩ := id shows
  obtain ⟨ws,walk,are⟩ := listed (gives shows) n all
  obtain ⟨o,e,run,ol,el,_,rest,new,old⟩ := loop_exact patch output.val.length walk 0#usize output (by rw [are]; exact order) rfl inp
  rw [are] at rest new old
  have old := fun j (h : Inside l j) => old j (.inr (.inr h))
  have new := fun j (a : j < e.val) (h : ¬ Inside l j) => new j (Nat.zero_le _) a h
  obtain ⟨size,sub,wsub,sv⟩ := Straight.minusSize patch.output.end patch.output.start (by omega)
  have sized : bald_output_patch_windows.bald_output_patch_validate.ValidatedRange.len patch.output = ok size := by
    unfold bald_output_patch_windows.bald_output_patch_validate.ValidatedRange.len
    simp only [sub,wsub]
  have same : output.len = size := UScalar.eq_of_val_eq (by rw [Slice.len_val]; change output.val.length = _; omega)
  have start (tail : Slice Std.U8 × Std.Usize → Result (Slice Std.U8)) (r : Slice Std.U8) (h : tail (o,e) = ok r) :
      (do
        let vr ← bald_output_patch_windows.bald_output_patch_validate.ValidatedWindowPatch.impl.output patch
        let right_val ← bald_output_patch_windows.bald_output_patch_validate.ValidatedRange.len vr
        massert (output.len = right_val)
        let wv ← bald_output_patch_windows.bald_output_patch_validate.ValidatedWindowPatch.relative_windows patch
        let iter ← bald_output_patch_windows.bald_input_patch_spans.union.WindowView.iter wv
        let x ← copy_window_loop patch iter output patch.output patch.windows patch.slot 0#usize
        tail x) = ok r := by
    refine (Straight.pass (x := patch.output) rfl _).trans ?_
    refine (Straight.pass (x := size) sized _).trans ?_
    refine (Straight.pass (x := ()) (by simp [massert,same]) _).trans ?_
    refine (Straight.pass (x := patch.windows) rfl _).trans ?_
    refine (Straight.pass (x := ⟨⟨0#usize,n⟩,patch.windows⟩) ((Straight.pass len _).trans rfl) _).trans ?_
    exact (Straight.pass run _).trans h
  have olen : o.len.val = o.val.length := Slice.len_val _
  by_cases more : e.val < o.val.length
  · obtain ⟨⟨s,back⟩,cut,sv,sl,put⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨e⟩ o
      (by change e.val ≤ o.val.length; omega))
    obtain ⟨t,cut',tv,tl⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨e⟩ patch.input
      (by change e.val ≤ patch.input.val.length; rw [inp]; omega))
    have sl : s.val.length = o.val.length - e.val := sl
    have tl : t.val.length = patch.input.val.length - e.val := tl
    have copy := copy_gap_exact s t (by omega)
    have cutout : patch.input.val.drop e.val = patch.input.val.slice e.val o.val.length := by
      simp only [List.slice]; exact (List.take_of_length_le (by simp; omega)).symm
    have is (j : Nat) : (back t).val[j]? = if e.val ≤ j ∧ j < o.val.length then patch.input.val[j]? else o.val[j]? := by
      rw [put t,tv,cutout]
      exact splice _ _ _ _ (show e.val ≤ o.val.length from Nat.le_of_lt more) (le_refl _) (by rw [ol,inp]) j
    refine ⟨back t,start _ _ ?_,by rw [put t,List.length_setSlice!]; exact ol,fun j => ?_⟩
    · refine (ite_eq_left (show e < o.len by change e.val < o.len.val; omega)).trans ?_
      refine (Straight.pass (x := (s,back)) cut _).trans ?_
      refine (Straight.pass (x := patch.input) rfl _).trans ?_
      refine (Straight.pass cut' _).trans ?_
      exact (Straight.pass copy _).trans rfl
    · by_cases h : Inside l j
      · refine .inl ⟨h,?_⟩
        rw [is,ite_eq_right fun c => rest j c.1 h]; exact old j h
      · refine .inr ⟨h,?_⟩
        rw [is]
        by_cases c : e.val ≤ j ∧ j < o.val.length
        · exact ite_eq_left c
        · rw [ite_eq_right c]
          by_cases d : j < e.val
          · exact new j d h
          · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  · refine ⟨o,start _ _ (ite_eq_right (show ¬ e < o.len by change ¬ e.val < o.len.val; omega)),ol,fun j => ?_⟩
    by_cases h : Inside l j
    · exact .inl ⟨h,old j h⟩
    · refine .inr ⟨h,?_⟩
      by_cases d : j < e.val
      · exact new j d h
      · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

#print axioms explicit
#print axioms copy_window_exact

end CopyWindow
