import FrameRuns

/-! The loop that writes the records of one run. Whatever fills a record gets only that record's bytes, so each byte of the
run comes from the record that holds it, or is a gap. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_runs
namespace FrameFill

/-- What the loop needs of the code that fills records. `Inv i` holds of its state before record `i`, and `Bad` of its errors. -/
structure Writes {W E : Type} (inst : Render W E) (Inv : Nat → W → Prop) (spans : FrameRuns.Spans) (bytes : Nat → List Std.U8)
    (last : Nat) (Bad : E → Prop) : Prop where
  render : ∀ (i : Std.Usize) (w : W) (p : Std.U64 × Std.U64) (s : Slice Std.U8), i.val < last → spans[i.val]? = some p → Inv i.val w →
    s.val.length = p.2.val → ∃ r w' s', inst.render w i s = ok (r,w',s') ∧ s'.val.length = s.val.length ∧ (∀ e, r = .Err e → Bad e) ∧
      (r = .Ok () → s'.val = bytes i.val ∧ Inv (i.val+1) w')
  clear : ∀ s, ∃ s', inst.clear s = ok s' ∧ s'.val = List.replicate s.val.length 0#u8

theorem spliced (old new : List Std.U8) (at_ k : Nat) (fit : at_+new.length ≤ old.length) :
    (old.setSlice! at_ new)[k]? = if at_ ≤ k ∧ k < at_+new.length then new[k-at_]? else old[k]? := by
  split
  · rw [List.setSlice!_getElem?_middle]; omega
  · rcases Nat.lt_or_ge k at_ with lt | ge
    · rw [List.setSlice!_getElem?_prefix]; omega
    · rw [List.setSlice!_getElem?_suffix]; omega

theorem difference (x y : Std.Usize) (h : y.val ≤ x.val) : ∃ z, Std.Usize.checked_sub x y = some z ∧ z.val = x.val-y.val := by
  have := Std.Usize.checked_sub_bv_spec x y
  cases e : Std.Usize.checked_sub x y with
  | some z => rw [e] at this; exact ⟨z,rfl,by scalar_tac⟩
  | none => rw [e] at this; simp only at this; scalar_tac

theorem sum (x y : Std.Usize) (h : x.val+y.val ≤ Std.Usize.max) : ∃ z, Std.Usize.checked_add x y = some z ∧ z.val = x.val+y.val := by
  have := Std.Usize.checked_add_bv_spec x y
  cases e : Std.Usize.checked_add x y with
  | some z => rw [e] at this; exact ⟨z,rfl,by scalar_tac⟩
  | none => rw [e] at this; simp only at this; scalar_tac

theorem narrow (x : Std.U64) (h : x.val ≤ Std.Usize.max) : (UScalar.cast .Usize x : Std.Usize).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq .Usize x (by scalar_tac)

/-- The bytes before a record. -/
theorem gap {W E : Type} {inst : Render W E} (zero : ∀ s, ∃ s', inst.clear s = ok s' ∧ s'.val = List.replicate s.val.length 0#u8)
    (clear : Bool) (out : Slice Std.U8) (previous at_ : Std.Usize) (order : previous.val ≤ at_.val) (fit : at_.val ≤ out.val.length) :
    ∃ out' : Slice Std.U8, (if clear then
        if previous < at_ then do
          let (s,back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out { start := previous, «end» := at_ }
          let s1 ← inst.clear s
          ok (back s1)
        else ok out
      else ok out) = ok out' ∧ out'.val.length = out.val.length ∧
      ∀ k, out'.val[k]? = if clear ∧ previous.val ≤ k ∧ k < at_.val then some 0#u8 else out.val[k]? := by
  cases clear with
  | false => exact ⟨out,rfl,rfl,fun k => by simp⟩
  | true =>
    by_cases some_ : previous < at_
    · have inside : previous ≤ at_ ∧ at_.val ≤ out.length := ⟨by scalar_tac,by scalar_tac⟩
      obtain ⟨s',run,is⟩ := zero (.from (out.val.slice previous at_) (by scalar_tac))
      have len : s'.val.length = at_.val-previous.val := by rw [is]; simp [List.slice]; omega
      refine ⟨.from (out.val.setSlice! previous s'.val) (by simp),?_,by simp,fun k => ?_⟩
      · simp only [ite_true,some_,core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeUsizeSlice.index_mut,inside,
          and_self,bind_ok,uncurry_apply_pair,run]
      · have := spliced out.val s'.val previous.val k (by omega)
        simp only [Slice.from_val,this,true_and,len]
        rw [show previous.val+(at_.val-previous.val) = at_.val by omega]
        split
        · rename_i h
          rw [is,List.getElem?_replicate]
          simp only [List.length_replicate,is] at len
          simp only [ite_eq_left_iff,not_lt]; omega
        · rfl
    · refine ⟨out,by simp only [ite_true,some_,ite_false],rfl,fun k => ?_⟩
      have : ¬(previous.val ≤ k ∧ k < at_.val) := by scalar_tac
      simp only [true_and,this,ite_false]

/-- The byte at offset `x` of the section belongs to a record from `first` up to `last`. -/
def Covered (spans : FrameRuns.Spans) (first last x : Nat) : Prop :=
  ∃ i p, first ≤ i ∧ i < last ∧ spans[i]? = some p ∧ p.1.val ≤ x ∧ x < p.1.val+p.2.val

/-- What the loop leaves in `new`, from position `previous` on. -/
structure Left (spans : FrameRuns.Spans) (bytes : Nat → List Std.U8) (clear : Bool) (first last base previous : Nat)
    (old new : List Std.U8) : Prop where
  record : ∀ i p j, first ≤ i → i < last → spans[i]? = some p → j < p.2.val → new[p.1.val+j-base]? = (bytes i)[j]?
  other : ∀ k, previous ≤ k → k < old.length → ¬Covered spans first last (base+k) → new[k]? = if clear then some 0#u8 else old[k]?

variable {R W E : Type} {records : Records R} {inst : Render W E} {source : R} {spans : FrameRuns.Spans}
  {Inv : Nat → W → Prop} {bytes : Nat → List Std.U8} {Bad : E → Prop}

theorem loop_exact (lists : FrameRuns.Lists records source spans) (size : Nat) (fits : FrameRuns.Fits size 0 spans)
    (clear : Bool) (last base : Std.Usize) (writes : Writes inst Inv spans bytes last.val Bad) (known : last.val ≤ spans.length) (length : Nat)
    (wide : base.val+length ≤ Std.Usize.max) (room : ∀ i p, i < last.val → spans[i]? = some p → p.1.val+p.2.val ≤ base.val+length) :
    ∀ (n : Nat) (i previous : Std.Usize) (w : W) (out : Slice Std.U8), last.val-i.val = n → i.val ≤ last.val → out.val.length = length →
      previous.val ≤ length → (∀ p, i.val < last.val → spans[i.val]? = some p → base.val+previous.val ≤ p.1.val) → Inv i.val w →
      ∃ r w' out', fill_loop clear records inst source w last base out previous i = ok (r,w',out') ∧ out'.val.length = length ∧
        (r = .Ok () ∨ ∃ e, r = .Err (.Render e) ∧ Bad e) ∧ (∀ k, k < previous.val → out'.val[k]? = out.val[k]?) ∧
        (∀ k, k < length → Covered spans i.val last.val (base.val+k) ∨ out'.val[k]? = out.val[k]? ∨ clear ∧ out'.val[k]? = some 0#u8) ∧
        (r = .Ok () → Inv last.val w' ∧ Left spans bytes clear i.val last.val base.val previous.val out.val out'.val)
  | 0, i, previous, w, out, left, le, len, prev, order, inv => by
    have same : i.val = last.val := by omega
    have past : ¬i < last := by scalar_tac
    have none_ (x : Nat) : ¬Covered spans i.val last.val x := by rintro ⟨j,_,a,b,_⟩; omega
    cases clear with
    | false =>
      refine ⟨.Ok (),w,out,LoopRounds.last ?_,len,.inl rfl,fun _ _ => rfl,fun _ _ => .inr (.inl rfl),
        fun _ => ⟨same ▸ inv,fun j _ _ a b => by omega,fun _ _ _ _ => rfl⟩⟩
      simp only [fill_loop.body,past,ite_false,Bool.false_eq_true]
    | true =>
      have inside : previous.val ≤ out.length := by scalar_tac
      obtain ⟨s',run,is⟩ := writes.clear (out.drop previous)
      have size_ : s'.val.length = out.val.length-previous.val := by rw [is]; simp
      have spots (k : Nat) := spliced out.val s'.val previous.val k (by omega)
      have zeros (k : Nat) (a : previous.val ≤ k) (b : k < length) : (out.val.setSlice! previous.val s'.val)[k]? = some 0#u8 := by
        rw [spots k,ite_eq_left (by omega),is,List.getElem?_replicate]
        simp only [List.length_replicate,is] at size_
        simp only [ite_eq_left_iff,not_lt]; omega
      have before (k : Nat) (a : k < previous.val) : (out.val.setSlice! previous.val s'.val)[k]? = out.val[k]? := by
        rw [spots k,ite_eq_right (by omega)]
      refine ⟨.Ok (),w,.from (out.val.setSlice! previous.val s'.val) (by simp),LoopRounds.last ?_,by simpa using len,.inl rfl,?_,?_,
        fun _ => ⟨same ▸ inv,fun j _ _ a b => by omega,?_⟩⟩
      · simp only [fill_loop.body,past,ite_false,ite_true,core.slice.index.Slice.index_mut,
          core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,inside,bind_ok,uncurry_apply_pair,run]
      · intro k a; simpa only [Slice.from_val] using before k a
      · intro k a
        rcases Nat.lt_or_ge k previous.val with lt | ge
        · exact .inr (.inl (by simpa only [Slice.from_val] using before k lt))
        · exact .inr (.inr ⟨rfl,by simpa only [Slice.from_val] using zeros k ge a⟩)
      · intro k a b _
        simpa only [Slice.from_val,ite_true] using zeros k a (by omega)
  | n+1, i, previous, w, out, left, le, len, prev, order, inv => by
    have inside : i < last := by scalar_tac
    have lt : i.val < last.val := by omega
    have small : i.val+(1#usize : Std.Usize).val ≤ Std.Usize.max := by scalar_tac
    have get := List.getElem?_eq_getElem (show i.val < spans.length by omega)
    generalize spans[i.val]'(by omega) = p at get
    obtain ⟨start,size_⟩ := p
    have asks := lists.span i _ get
    have low := order _ lt get
    have high := room _ _ lt get
    simp only at low high
    have start_ := narrow start (by omega)
    have size__ := narrow size_ (by omega)
    obtain ⟨at_,sub,is⟩ := difference (UScalar.cast .Usize start) base (by omega)
    obtain ⟨out1,cleared,len1,spots1⟩ := gap writes.clear clear out previous at_ (by omega) (by omega)
    obtain ⟨stop,add,end_⟩ := sum at_ (UScalar.cast .Usize size_) (by omega)
    have cut : at_ ≤ stop ∧ stop.val ≤ out1.length := ⟨by scalar_tac,by scalar_tac⟩
    have cutLen : (Slice.from (out1.val.slice at_ stop) (by scalar_tac) : Slice Std.U8).val.length = size_.val := by
      simp [List.slice]; omega
    obtain ⟨r,w1,s1,render,lenS,bad,good⟩ := writes.render i w _ (.from (out1.val.slice at_ stop) (by scalar_tac)) lt get inv cutLen
    rw [cutLen] at lenS
    have back : s1.length = stop.val-at_.val := by scalar_tac
    let out2 : Slice Std.U8 := .from (out1.val.setSlice! at_.val s1.val) (by simp)
    have len2 : out2.val.length = length := by simp only [out2,Slice.from_val,List.length_setSlice!]; omega
    have spots2 (k : Nat) : out2.val[k]? = if at_.val ≤ k ∧ k < stop.val then s1.val[k-at_.val]?
        else if clear ∧ previous.val ≤ k ∧ k < at_.val then some 0#u8 else out.val[k]? := by
      simp only [out2,Slice.from_val]
      rw [spliced _ _ _ _ (by omega),lenS,show at_.val+size_.val = stop.val by omega,spots1]
    have mine (k : Nat) (a : at_.val ≤ k) (b : k < stop.val) : Covered spans i.val last.val (base.val+k) :=
      ⟨i.val,_,Nat.le_refl _,lt,get,by simp only; omega,by simp only; omega⟩
    cases r with
    | Err e =>
      refine ⟨.Err (.Render e),w1,out2,LoopRounds.last ?_,len2,.inr ⟨e,rfl,bad e rfl⟩,?_,?_,fun h => by cases h⟩
      · simp only [fill_loop.body,inside,ite_true,asks,bind_ok,uncurry_apply_pair,lift,sub,cleared,add,core.slice.Slice.get_mut,
          core.slice.index.SliceIndexRangeUsizeSlice.get_mut,cut,and_self,render,back,_root_.dite_true,out2]
      · intro k a; rw [spots2,ite_eq_right (by omega),ite_eq_right (by omega)]
      · intro k a
        by_cases c : at_.val ≤ k ∧ k < stop.val
        · exact .inl (mine k c.1 c.2)
        · rw [spots2,ite_eq_right c]
          split
          · rename_i h; exact .inr (.inr ⟨h.1,rfl⟩)
          · exact .inr (.inl rfl)
    | Ok u =>
      obtain ⟨content,inv1⟩ := good rfl
      obtain ⟨next,plus,wrap,one⟩ := Straight.plusSize i 1#usize small
      have one : next.val = i.val+1 := by simpa using one
      have both := And.intro plus wrap
      have later (j : Nat) (q) (a : i.val < j) (b : spans[j]? = some q) : base.val+stop.val ≤ q.1.val := by
        have := FrameRuns.apart fits _ _ _ _ a get b
        simp only at this; omega
      have step : fill_loop.body clear records inst source last base w out previous i = ok (.cont (w1,out2,stop,next)) := by
        simp only [fill_loop.body,inside,ite_true,asks,bind_ok,uncurry_apply_pair,lift,sub,cleared,add,core.slice.Slice.get_mut,
          core.slice.index.SliceIndexRangeUsizeSlice.get_mut,cut,and_self,render,back,_root_.dite_true,out2,both]
      obtain ⟨r,w',out',run,len',kind,before,frame,done_⟩ := loop_exact lists size fits clear last base writes known length wide room
        n next stop w1 out2 (by omega) (by omega) len2 (by omega) (fun q _ b => later _ q (by omega) b) (one ▸ inv1)
      refine ⟨r,w',out',?_,len',kind,?_,?_,?_⟩
      · unfold fill_loop at run ⊢
        exact (LoopRounds.more (x := (w,out,previous,i)) (y := (w1,out2,stop,next)) step).trans run
      · intro k a; rw [before k (by omega),spots2,ite_eq_right (by omega),ite_eq_right (by omega)]
      · intro k a
        rcases Nat.lt_or_ge k stop.val with lt' | ge
        · rw [before k lt',spots2]
          by_cases c : at_.val ≤ k ∧ k < stop.val
          · exact .inl (mine k c.1 c.2)
          · rw [ite_eq_right c]
            split
            · rename_i h; exact .inr (.inr ⟨h.1,rfl⟩)
            · exact .inr (.inl rfl)
        · rcases frame k a with ⟨j,q,x,y⟩ | same | zero
          · exact .inl ⟨j,q,by omega,y⟩
          · rw [same,spots2,ite_eq_right (by omega),ite_eq_right (by omega)]; exact .inr (.inl rfl)
          · exact .inr (.inr zero)
      · intro ok_
        obtain ⟨invL,l⟩ := done_ ok_
        refine ⟨invL,fun j q x a b c d => ?_,fun k a b c => ?_⟩
        · rcases Nat.lt_or_ge i.val j with more | same
          · exact l.record j q x (by omega) b c d
          · obtain rfl : j = i.val := by omega
            rw [get] at c; cases c
            simp only at d ⊢
            rw [before _ (by omega),spots2,ite_eq_left (by omega),content]
            congr 1; omega
        · have out_ : ¬(at_.val ≤ k ∧ k < stop.val) := fun h => c (mine k h.1 h.2)
          rcases Nat.lt_or_ge k stop.val with lt' | ge
          · rw [before k lt',spots2,ite_eq_right out_]
            have : previous.val ≤ k ∧ k < at_.val := by omega
            simp only [this,and_self,and_true]
          · have same : out2.val[k]? = out.val[k]? := by rw [spots2,ite_eq_right out_,ite_eq_right (by omega)]
            rw [l.other k ge (by omega) (fun ⟨j,q,x,y⟩ => c ⟨j,q,by omega,y⟩),same]

/-- **Each record's bytes go where the plan puts them, and nothing else changes.** `out` holds the section from `base` on, and
the records from `first` up to `last` lie inside. Then the loop returns. Outside these records it leaves a byte alone or, with
`clear`, makes it zero, even after an error. If it succeeds, each record holds what its renderer wrote. -/
theorem fill_exact (lists : FrameRuns.Lists records source spans) (size : Nat) (fits : FrameRuns.Fits size 0 spans) (clear : Bool)
    (first last base : Std.Usize) (w : W) (out : Slice Std.U8) (writes : Writes inst Inv spans bytes last.val Bad) (order : first.val ≤ last.val)
    (known : last.val ≤ spans.length) (start : ∀ p, first.val < last.val → spans[first.val]? = some p → base.val ≤ p.1.val)
    (wide : base.val+out.val.length ≤ Std.Usize.max)
    (room : ∀ i p, i < last.val → spans[i]? = some p → p.1.val+p.2.val ≤ base.val+out.val.length) (inv : Inv first.val w) :
    ∃ r w' out', fill clear records inst source w first last base out = ok (r,w',out') ∧ out'.val.length = out.val.length ∧
      (r = .Ok () ∨ ∃ e, r = .Err (.Render e) ∧ Bad e) ∧
      (∀ k, k < out.val.length → Covered spans first.val last.val (base.val+k) ∨ out'.val[k]? = out.val[k]? ∨ clear ∧ out'.val[k]? = some 0#u8) ∧
      (r = .Ok () → Inv last.val w' ∧ Left spans bytes clear first.val last.val base.val 0 out.val out'.val) := by
  obtain ⟨r,w',out',run,len,kind,_,frame,done_⟩ := loop_exact lists size fits clear last base writes known out.val.length wide room _ first
    0#usize w out rfl order rfl (by simp) (fun p a b => by simpa using start p a b) inv
  exact ⟨r,w',out',run,len,kind,frame,done_⟩

#print axioms fill_exact
end FrameFill
