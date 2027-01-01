import PreviewBytes
import WindowGaps

/-! A read of the patched image, for any list of checked operations and any range. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_patch bald_output_patch.bald_output_patch_validate PreviewBytes WindowGaps
open bald_output_patch.bald_input_patch_spans.union (WindowView)
open bald_output_patch.bald_input_patch_spans (PatchWindow)
set_option linter.unusedSimpArgs false
namespace PreviewRead
variable {σ : Type} [Foreign σ]

def num (w : PatchWindow) : Nat × Nat := (w.start.val,w.end.val)

instance (l : Windows) (k : Nat) : Decidable (Inside l k) := inferInstanceAs (Decidable (∃ w ∈ l, w.1 ≤ k ∧ k < w.2))

/-- The windows that a view gives, by index. -/
def Shows (v : WindowView) (l : Windows) : Prop :=
  (∃ n, WindowView.len v = ok n ∧ n.val = l.length) ∧ ∀ i : Std.Usize, ∃ o, WindowView.get v i = ok o ∧ o.map num = l[i.val]?

/-- Byte `k` of a contribution lies in one of the windows. -/
def Kept (v : WindowView) (k : Nat) : Prop := ∃ i w, WindowView.get v i = ok (some w) ∧ w.start.val ≤ k ∧ k < w.end.val

theorem kept {v : WindowView} {l : Windows} (h : Shows v l) (k : Nat) : Kept v k ↔ Inside l k := by
  constructor
  · rintro ⟨i,w,run,lo,hi⟩
    obtain ⟨o,run',is⟩ := h.2 i
    obtain rfl : some w = o := by simpa [run] using run'
    exact ⟨num w,List.mem_of_getElem? is.symm,lo,hi⟩
  · rintro ⟨w,mem,lo,hi⟩
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
    obtain ⟨n,_,isn⟩ := h.1
    have top : i ≤ Std.Usize.max := by have : n.val ≤ Std.Usize.max := by scalar_tac
                                       omega
    let j := UScalar.ofNatCore (ty := .Usize) i (by scalar_tac)
    obtain ⟨o,run,is⟩ := h.2 j
    have : o.map num = some l[i] := by rw [is]; exact List.getElem?_eq_getElem lt
    obtain ⟨w,rfl,e⟩ := Option.map_eq_some_iff.mp this
    exact ⟨j,w,run,by rw [← e] at lo; exact lo,by rw [← e] at hi; exact hi⟩

/-- `data` lies at `a`, up to `b`, except where windows keep the old bytes. -/
def around (a b : Nat) (l : Windows) (data : List Std.U8) (m : Image) : Image :=
  fun j => if a ≤ j ∧ j < b ∧ ¬ Inside l (j - a) then data[j - a]? else m j

theorem get_exact {v : WindowView} {l : Windows} (h : Shows v l) (i : Std.Usize) (lt : i.val < l.length) :
    ∃ w, WindowView.get v i = ok (some w) ∧ num w = l[i.val] := by
  obtain ⟨o,run,is⟩ := h.2 i
  rw [List.getElem?_eq_getElem lt] at is
  obtain ⟨w,rfl,e⟩ := Option.map_eq_some_iff.mp is
  exact ⟨w,run,e⟩

private theorem again {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} (h : body x = ok (.cont y)) : loop body x = loop body y := by
  rw [loop.eq_def,h]
  simp only [bind_ok]

/-- The search finds where a predicate that holds for a prefix of the windows stops holding. -/
theorem point_exact {F : Type} (call : core.ops.function.FnMut F PatchWindow Bool) (f : F) (v : WindowView) (l : Windows) (shows : Shows v l)
    (p : Nat × Nat → Bool) (calls : ∀ w, num w ∈ l → call.call_mut f w = ok (p (num w),f))
    (down : ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i ≤ j → p l[j] = true → p l[i] = true) :
    ∃ k, WindowView.partition_point call v f = ok k ∧ k.val ≤ l.length ∧
      (∀ (i : Nat) (h : i < l.length), i < k.val → p l[i] = true) ∧ ∀ (i : Nat) (h : i < l.length), k.val ≤ i → p l[i] = false := by
  obtain ⟨⟨n,len,isn⟩,_⟩ := id shows
  have go : ∀ (d : Nat) (a b : Std.Usize), b.val - a.val ≤ d → a.val ≤ b.val → b.val ≤ l.length →
      (∀ (i : Nat) (h : i < l.length), i < a.val → p l[i] = true) → (∀ (i : Nat) (h : i < l.length), b.val ≤ i → p l[i] = false) →
      ∃ k, WindowView.partition_point_loop call v f a b = ok k ∧ k.val ≤ l.length ∧
        (∀ (i : Nat) (h : i < l.length), i < k.val → p l[i] = true) ∧ ∀ (i : Nat) (h : i < l.length), k.val ≤ i → p l[i] = false := by
    intro d
    induction d with
    | zero =>
      intro a b near le top lo hi
      refine ⟨a,?_,by omega,lo,fun i h x => hi i h (by omega)⟩
      rw [WindowView.partition_point_loop,loop.eq_def]
      simp only [WindowView.partition_point_loop.body,ite_eq_right (show ¬ a < b by change ¬ a.val < b.val; omega),bind_ok]
    | succ d ih =>
      intro a b near le top lo hi
      by_cases lt : a.val < b.val
      swap
      · refine ⟨a,?_,by omega,lo,fun i h x => hi i h (by omega)⟩
        rw [WindowView.partition_point_loop,loop.eq_def]
        simp only [WindowView.partition_point_loop.body,ite_eq_right (show ¬ a < b from lt),bind_ok]
      obtain ⟨g,sub,wsub,isg⟩ := Straight.minusSize b a le
      obtain ⟨q,div,isq⟩ := UScalar.div_spec g (y := 2#usize) (by simp)
      have two : (2#usize : Std.Usize).val = 2 := by simp
      have isq : q.val = g.val / 2 := by simpa [two] using isq
      obtain ⟨c,add,wadd,isc⟩ := Straight.plusSize a q (by scalar_tac)
      have one : (1#usize : Std.Usize).val = 1 := by simp
      obtain ⟨c',inc,winc,isc'⟩ := Straight.plusSize c 1#usize (by scalar_tac)
      rw [one] at isc'
      have in_ : c.val < l.length := by omega
      obtain ⟨w,get,isw⟩ := get_exact shows c in_
      have said := calls w (by rw [isw]; exact List.getElem_mem _)
      rw [isw] at said
      cases yes : p l[c.val] with
      | true =>
        rw [yes] at said
        obtain ⟨k,run,rest⟩ := ih c' b (by omega) (by omega) top (fun i h x => down i c.val h in_ (by omega) yes) hi
        refine ⟨k,?_,rest⟩
        rw [WindowView.partition_point_loop,again (y := (f,c',b)) (by
          simp only [WindowView.partition_point_loop.body,ite_eq_left (show a < b from lt),sub,wsub,div,add,wadd,get,core.option.Option.unwrap,ofOption,said,inc,winc,
          bind_ok,lift,uncurry,ite_true])]
        exact run
      | false =>
        rw [yes] at said
        obtain ⟨k,run,rest⟩ := ih a c (by omega) (by omega) (by omega) lo (fun i h x => by
          cases is : p l[i] with
          | false => rfl
          | true => rw [down c.val i in_ h x is] at yes; cases yes)
        refine ⟨k,?_,rest⟩
        rw [WindowView.partition_point_loop,again (y := (f,a,c)) (by
          simp only [WindowView.partition_point_loop.body,ite_eq_left (show a < b from lt),sub,wsub,div,add,wadd,get,core.option.Option.unwrap,ofOption,said,
          bind_ok,lift,uncurry,ite_false,Bool.false_eq_true])]
        exact run
  obtain ⟨k,run,rest⟩ := go n.val 0#usize n (by simp) (by simp) (by omega) (fun i h x => by simp at x) (fun i h x => by omega)
  refine ⟨k,?_,rest⟩
  unfold WindowView.partition_point
  simp only [len,bind_ok]
  exact run

theorem ordered_get {len at_ : Nat} {l : Windows} (h : Ordered len at_ l) (i : Nat) (lt : i < l.length) :
    at_ ≤ l[i].1 ∧ l[i].1 ≤ l[i].2 ∧ l[i].2 ≤ len ∧ ∀ (j : Nat) (hj : j < l.length), i < j → l[i].2 ≤ l[j].1 := by
  induction l generalizing at_ i with
  | nil => simp at lt
  | cons w l ih =>
    obtain ⟨a,b,c⟩ := h
    cases i with
    | zero =>
      refine ⟨a,b,ordered_le c,fun j hj x => ?_⟩
      obtain ⟨j,rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1,by omega⟩
      simpa using (ih c j (by simpa using hj)).1
    | succ i =>
      obtain ⟨p,q,r,s⟩ := ih c i (by simpa using lt)
      refine ⟨by simp only [List.getElem_cons_succ]; omega,q,r,fun j hj x => ?_⟩
      obtain ⟨j,rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1,by omega⟩
      simpa using s j (by simpa using hj) (by omega)

theorem ordered_drop {len at_ : Nat} {l : Windows} (h : Ordered len at_ l) (i : Nat) : Ordered len at_ (l.drop i) := by
  have weaker {len a b : Nat} {l : Windows} (h : Ordered len b l) (le : a ≤ b) : Ordered len a l := by
    cases l with
    | nil => exact Nat.le_trans le h
    | cons w l => exact ⟨Nat.le_trans le h.1,h.2⟩
  induction l generalizing at_ i with
  | nil => simpa using h
  | cons w l ih =>
    cases i with
    | zero => exact h
    | succ i => exact weaker (ih h.2.2 i) (Nat.le_trans h.1 h.2.1)

/-- A checked window contribution. -/
structure Placed (p : ValidatedWindowPatch) (l : Windows) : Prop where
  order : p.output.start.val ≤ p.output.end.val
  input : p.input.val.length = p.output.end.val - p.output.start.val
  shows : Shows p.windows l
  windows : Ordered (p.output.end.val - p.output.start.val) 0 l

/-- The windows with the other indices have no byte in the range. -/
theorem near_exact (p : ValidatedWindowPatch) (l : Windows) (placed : Placed p l) (r : Range) (le : r.start.val ≤ r.end.val) :
    ∃ a b, preview.near p r = ok ⟨a,b⟩ ∧ b.val ≤ l.length ∧ ∀ (i : Nat) (h : i < l.length), (i < a.val ∨ b.val ≤ i) →
      ∀ j, r.start.val ≤ j → j < r.end.val → ¬ (p.output.start.val + l[i].1 ≤ j ∧ j < p.output.start.val + l[i].2) := by
  obtain ⟨order,_,shows,windows⟩ := placed
  obtain ⟨⟨n,len,isn⟩,_⟩ := id shows
  have every : ∃ a b, (ok ⟨0#usize,n⟩ : Result Range) = ok ⟨a,b⟩ ∧ b.val ≤ l.length ∧ ∀ (i : Nat) (h : i < l.length), (i < a.val ∨ b.val ≤ i) →
      ∀ j, r.start.val ≤ j → j < r.end.val → ¬ (p.output.start.val + l[i].1 ≤ j ∧ j < p.output.start.val + l[i].2) :=
    ⟨0#usize,n,rfl,by omega,fun i h x => by simp at x; omega⟩
  unfold preview.near
  simp only [ValidatedWindowPatch.impl.output,ValidatedRange.as_range,ValidatedWindowPatch.relative_windows,len,bind_ok]
  split
  · exact every
  obtain ⟨g,sub,wsub,_⟩ := Straight.minusSize r.end r.start le
  obtain ⟨q,sub',wsub',_⟩ := Straight.minusSize p.output.end p.output.start order
  simp only [ValidatedRange.len,sub,wsub,sub',wsub',bind_ok,lift]
  split
  · exact every
  have top : p.output.end.val ≤ Std.Usize.max := by scalar_tac
  have bound (w : PatchWindow) (h : num w ∈ l) : w.start.val ≤ w.end.val ∧ p.output.start.val + w.end.val ≤ Std.Usize.max := by
    obtain ⟨i,lt,e⟩ := List.getElem_of_mem h
    obtain ⟨_,b,c,_⟩ := ordered_get windows i lt
    rw [e] at b c
    have b : w.start.val ≤ w.end.val := b
    have c : w.end.val ≤ _ := c
    omega
  obtain ⟨a,run,at_,before,_⟩ := point_exact preview.near.closure.Insts.CoreOpsFunctionFnMutTuplePatchWindowBool (p.output.start,r) p.windows l shows
    (fun w => decide (p.output.start.val + w.2 ≤ r.start.val)) (by
      intro w h
      obtain ⟨z,add,wadd,isz⟩ := Straight.plusSize p.output.start w.end (bound w h).2
      rw [show decide (p.output.start.val + (num w).2 ≤ r.start.val) = decide (z.val ≤ r.start.val) by rw [isz]; rfl]
      exact (Straight.pass (x := z) (by simp only [add,wadd,lift]) _).trans rfl) (by
      intro i j hi hj x h
      simp only [decide_eq_true_eq] at h ⊢
      rcases Nat.lt_or_eq_of_le x with x | rfl
      · have := (ordered_get windows i hi).2.2.2 j hj x
        have := (ordered_get windows j hj).2.1
        omega
      · exact h)
  obtain ⟨b,run',bt,_,after⟩ := point_exact preview.near.closure_1.Insts.CoreOpsFunctionFnMutTuplePatchWindowBool (p.output.start,r) p.windows l shows
    (fun w => decide (p.output.start.val + w.1 < r.end.val)) (by
      intro w h
      obtain ⟨z,add,wadd,isz⟩ := Straight.plusSize p.output.start w.start (by have := bound w h; omega)
      rw [show decide (p.output.start.val + (num w).1 < r.end.val) = decide (z.val < r.end.val) by rw [isz]; rfl]
      exact (Straight.pass (x := z) (by simp only [add,wadd,lift]) _).trans rfl) (by
      intro i j hi hj x h
      simp only [decide_eq_true_eq] at h ⊢
      rcases Nat.lt_or_eq_of_le x with x | rfl
      · have := (ordered_get windows i hi).2.2.2 j hj x
        have := (ordered_get windows i hi).2.1
        omega
      · exact h)
  refine ⟨a,b,by simp only [run,run',bind_ok],bt,?_⟩
  intro i h x j lo hi
  rcases x with x | x
  · have := before i h x
    simp only [decide_eq_true_eq] at this
    omega
  · have := after i h x
    simp only [decide_eq_false_iff_not] at this
    omega

private theorem stop (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

private theorem advance (lo hi : Std.Usize) (h : lo.val < hi.val) :
    ∃ j : Std.Usize, j.val = lo.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  have small : lo.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]; omega
  let j := UScalar.ofNatCore (ty := .Usize) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt)
  have val : j.val = lo.val + 1 := rfl
  refine ⟨j,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

private theorem inside_cons (w : Nat × Nat) (l : Windows) (k : Nat) : Inside (w :: l) k ↔ (w.1 ≤ k ∧ k < w.2) ∨ Inside l k := by simp [Inside]

/-- The gaps before the last of these windows are copied. -/
private theorem gaps_from (r : Range) (base stop_ : Std.Usize) (v : WindowView) (input : Slice Std.U8) (l : Windows) (shows : Shows v l) (len : Nat)
    (isl : input.val.length = len) (top : base.val + len ≤ Std.Usize.max) (few : stop_.val ≤ l.length) :
    ∀ (n : Nat) (i at_ : Std.Usize) (a : Nat) (bytes : Slice Std.U8) (m : Image), stop_.val - i.val = n → at_.val = base.val + a →
      Ordered len a (l.drop i.val) → Views r m bytes.val → ∃ out e e', preview.gaps_loop ⟨i,stop_⟩ r bytes base v input at_ = ok (out,e) ∧
        e.val = base.val + e' ∧ a ≤ e' ∧ e' ≤ len ∧ (∀ k, Inside ((l.drop i.val).take n) k → k < e') ∧
        Views r (fun j => if base.val + a ≤ j ∧ j < base.val + e' ∧ ¬ Inside ((l.drop i.val).take n) (j - base.val)
          then input.val[j - base.val]? else m j) out.val := by
  intro n
  induction n with
  | zero =>
    intro i at_ a bytes m left isa order view
    refine ⟨bytes,at_,a,?_,isa,Nat.le_refl _,ordered_le order,by simp [Inside],views_same view fun j _ _ => ?_⟩
    · rw [preview.gaps_loop,loop.eq_def]
      simp only [preview.gaps_loop.body,stop i stop_ (by omega),bind_ok,uncurry]
    · rw [ite_eq_right (by omega)]
  | succ n ih =>
    intro i at_ a bytes m left isa order view
    have lt : i.val < l.length := by omega
    obtain ⟨j',isj,next⟩ := advance i stop_ (by omega)
    obtain ⟨w,get,isw⟩ := get_exact shows i lt
    rw [List.drop_eq_getElem_cons lt,← isw] at order ⊢
    obtain ⟨lo,mid,order⟩ := order
    have lo : a ≤ w.start.val := lo
    have mid : w.start.val ≤ w.end.val := mid
    have order : Ordered len w.end.val (l.drop (i.val + 1)) := order
    have end_ := ordered_le order
    obtain ⟨b,add,wadd,isb⟩ := Straight.plusSize base w.start (by omega)
    obtain ⟨c,sub,wsub,isc⟩ := Straight.minusSize at_ base (by omega)
    obtain ⟨d,sub',wsub',isd⟩ := Straight.minusSize b base (by omega)
    obtain ⟨at',add',wadd',isat⟩ := Straight.plusSize base w.end (by omega)
    obtain ⟨t,cut,tv,tl⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨c,d⟩ input
      (by change c.val ≤ d.val; omega) (by change d.val ≤ input.val.length; omega))
    have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) input ⟨c,d⟩ = ok t := cut
    have tl : t.val.length = d.val - c.val := tl
    have tv : t.val = input.val.slice c.val d.val := tv
    obtain ⟨mid_,step,view'⟩ := overlay_exact r ⟨at_,b⟩ bytes t m view (by change at_.val ≤ b.val; omega) (by change _ = b.val - at_.val; omega)
    obtain ⟨out,e,e',run,ise,ge,le,past,is⟩ := ih j' at' w.end.val mid_ _ (by omega) isat (by rw [isj]; exact order) view'
    rw [isj] at past is
    refine ⟨out,e,e',?_,ise,by omega,le,?_,views_same is fun j _ _ => ?_⟩
    · rw [preview.gaps_loop,again (y := (⟨j',stop_⟩,mid_,at')) (by
        simp only [preview.gaps_loop.body,next,get,core.option.Option.unwrap,ofOption,add,wadd,sub,wsub,sub',wsub',add',wadd',cut,step,bind_ok,lift,uncurry])]
      exact run
    · intro k h
      rw [List.take_succ_cons,inside_cons] at h
      rcases h with h | h
      · have : k < w.end.val := h.2
        omega
      · exact past k h
    · have later (h : Inside ((l.drop (i.val + 1)).take n) (j - base.val)) : w.end.val ≤ j - base.val := by
        obtain ⟨x,mem,hx⟩ := h
        exact (inside_ge order ⟨x,List.mem_of_mem_take mem,hx⟩).1
      simp only [List.take_succ_cons,inside_cons]
      change (if _ then _ else copied at_.val b.val t.val m j) = _
      by_cases h1 : base.val + w.end.val ≤ j
      · have out_ : ¬ ((num w).1 ≤ j - base.val ∧ j - base.val < (num w).2) := by
          change ¬ (w.start.val ≤ _ ∧ _ < w.end.val); omega
        have old : copied at_.val b.val t.val m j = m j := ite_eq_right (by omega)
        rw [old]
        by_cases h2 : j < base.val + e' ∧ ¬ Inside ((l.drop (i.val + 1)).take n) (j - base.val)
        · rw [ite_eq_left ⟨h1,h2⟩,ite_eq_left ⟨by omega,h2.1,fun h => h.elim out_ h2.2⟩]
        · rw [ite_eq_right (fun h => h2 h.2),ite_eq_right (fun h => h2 ⟨h.2.1,fun x => h.2.2 (.inr x)⟩)]
      · have none_ (z : base.val ≤ j) : ¬ Inside ((l.drop (i.val + 1)).take n) (j - base.val) := fun h => by have := later h; omega
        rw [ite_eq_right (fun h => h1 h.1)]
        by_cases h2 : at_.val ≤ j ∧ j < b.val
        · have out_ : ¬ ((num w).1 ≤ j - base.val ∧ j - base.val < (num w).2) := by
            change ¬ (w.start.val ≤ _ ∧ _ < w.end.val); omega
          rw [ite_eq_left ⟨by omega,by omega,fun h => h.elim out_ (none_ (by omega))⟩,copied,ite_eq_left h2,tv,List.slice,
            List.getElem?_take_of_lt (show j - at_.val < d.val - c.val by omega),List.getElem?_drop]
          congr 1; omega
        · rw [copied,ite_eq_right h2,ite_eq_right]
          intro h
          refine h.2.2 (.inl ?_)
          change w.start.val ≤ _ ∧ _ < w.end.val
          omega

/-- Bytes in a window keep their value, and the others get the contribution's. -/
theorem window_exact (p : ValidatedWindowPatch) (l : Windows) (placed : Placed p l) (r : Range) (le : r.start.val ≤ r.end.val)
    (bytes : Slice Std.U8) (m : Image) (view : Views r m bytes.val) :
    ∃ g out, preview.near p r = ok g ∧ preview.gaps r bytes p g = ok out ∧
      Views r (around p.output.start.val p.output.end.val l p.input.val m) out.val := by
  obtain ⟨a,b,near,few,others⟩ := near_exact p l placed r le
  obtain ⟨order,isl,shows,windows⟩ := placed
  have top : p.output.end.val ≤ Std.Usize.max := by scalar_tac
  obtain ⟨mid,e,e',run,ise,_,en,past,is⟩ := gaps_from r p.output.start b p.windows p.input l shows _ isl (by omega) few _ a p.output.start 0 bytes m
    rfl (by omega) (ordered_drop windows _) view
  obtain ⟨c,sub,wsub,isc⟩ := Straight.minusSize e p.output.start (by omega)
  obtain ⟨t,cut,tv,tl⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨c⟩ p.input
    (by change c.val ≤ p.input.val.length; omega))
  have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) p.input ⟨c⟩ = ok t := cut
  have tl : t.val.length = p.input.val.length - c.val := tl
  have tv : t.val = p.input.val.drop c.val := tv
  obtain ⟨out,last,done_⟩ := overlay_exact r ⟨e,p.output.end⟩ mid t _ is (by change e.val ≤ p.output.end.val; omega)
    (by change _ = p.output.end.val - e.val; omega)
  refine ⟨⟨a,b⟩,out,near,?_,views_same done_ fun j lo hi => ?_⟩
  · unfold preview.gaps
    simp only [ValidatedWindowPatch.impl.output,ValidatedRange.as_range,ValidatedWindowPatch.relative_windows,ValidatedWindowPatch.impl.input,
      run,bind_ok,uncurry,sub,wsub,lift,cut,last]
  -- The windows that were left out have no byte in the range.
  have same (z : p.output.start.val ≤ j) :
      Inside ((l.drop a.val).take (b.val - a.val)) (j - p.output.start.val) ↔ Inside l (j - p.output.start.val) := by
    constructor
    · rintro ⟨w,mem,hw⟩
      exact ⟨w,List.mem_of_mem_drop (List.mem_of_mem_take mem),hw⟩
    · rintro ⟨w,mem,hw⟩
      obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
      by_cases x : i < a.val ∨ b.val ≤ i
      · exact absurd (by omega) (others i lt x j lo hi)
      · refine ⟨l[i],List.mem_iff_getElem.mpr ⟨i - a.val,by simp; omega,?_⟩,hw⟩
        simp only [List.getElem_take,List.getElem_drop]
        congr 1; omega
  change (if e.val ≤ j ∧ j < p.output.end.val then t.val[j - e.val]? else if _ then _ else _) = _
  unfold around
  by_cases h1 : e.val ≤ j ∧ j < p.output.end.val
  · have out_ : ¬ Inside l (j - p.output.start.val) := fun h => by
      have := past _ ((same (by omega)).mpr h)
      omega
    rw [ite_eq_left h1,ite_eq_left ⟨by omega,h1.2,out_⟩,tv,List.getElem?_drop]
    congr 1; omega
  · rw [ite_eq_right h1]
    by_cases z : p.output.start.val ≤ j ∧ j < e.val
    · have s := same z.1
      by_cases h : Inside l (j - p.output.start.val)
      · rw [ite_eq_right (fun x => x.2.2 (s.mpr h)),ite_eq_right (fun x => x.2.2 h)]
      · rw [ite_eq_left ⟨by omega,by omega,fun x => h (s.mp x)⟩,ite_eq_left ⟨z.1,by omega,h⟩]
    · rw [ite_eq_right (by omega),ite_eq_right (by omega)]

/-- What one operation does to the image. Code rewrites come after everything that a preview shows. -/
noncomputable def does : ValidatedPatchOperation → Image → Image
  | .CodeRewrites _,m => m
  | .Window p,m => fun j => if p.output.end.val ≤ j ∧ j < p.slot.end.val then some 0#u8
      else open Classical in if p.output.start.val ≤ j ∧ j < p.output.end.val ∧ ¬ Kept p.windows (j - p.output.start.val)
        then p.input.val[j - p.output.start.val]? else m j
  | .Gaps p,m => zeroed p.output.end.val p.slot.end.val (placed p.copies.val m)
  | .FieldWrite w,m => copied w.output.start.val w.output.end.val (stored w) m
  | .Resize p,m => written p.writes.val (zeroed p.output.end.val p.slot.end.val (copied p.output.start.val p.output.end.val p.input.val m))

/-- What plan validation leaves in an operation: ranges in order, inside their slot and as long as their input. -/
def Fits : ValidatedPatchOperation → Prop
  | .CodeRewrites _ => True
  | .Window p => (∃ l, Placed p l) ∧ p.slot.start.val ≤ p.output.start.val ∧ p.output.end.val ≤ p.slot.end.val
  | .Gaps p => p.slot.start.val ≤ p.output.end.val ∧ p.output.end.val ≤ p.slot.end.val ∧
      ∀ c ∈ p.copies.val, Even c ∧ p.slot.start.val ≤ c.output.start.val ∧ c.output.end.val ≤ p.slot.end.val
  | .FieldWrite w => Short w
  | .Resize p => p.slot.start.val ≤ p.output.start.val ∧ p.output.start.val ≤ p.output.end.val ∧ p.output.end.val ≤ p.slot.end.val ∧
      p.input.val.length = p.output.end.val - p.output.start.val ∧
      ∀ w ∈ p.writes.val, Short w ∧ p.slot.start.val ≤ w.output.start.val ∧ w.output.end.val ≤ p.slot.end.val

/-- No instructions fill the operation's slack. -/
def Plain (executable : List (Std.Usize × Std.Usize)) : ValidatedPatchOperation → Prop
  | .CodeRewrites _ | .FieldWrite _ => True
  | .Window p => Quiet executable p.output.end.val p.slot.end.val
  | .Gaps p => Quiet executable p.output.end.val p.slot.end.val
  | .Resize p => Quiet executable p.output.end.val p.slot.end.val

/-- The range that an operation can write. -/
def reach : ValidatedPatchOperation → Option (Nat × Nat)
  | .CodeRewrites _ => none
  | .Window p => some (p.slot.start.val,p.slot.end.val)
  | .Gaps p => some (p.slot.start.val,p.slot.end.val)
  | .FieldWrite w => some (w.output.start.val,w.output.end.val)
  | .Resize p => some (p.slot.start.val,p.slot.end.val)

/-- The operation can write byte `j`. -/
def At (op : ValidatedPatchOperation) (j : Nat) : Prop := ∃ s ∈ reach op, s.1 ≤ j ∧ j < s.2

private theorem placed_outside (cs : List ValidatedCopy) (m : Image) (j : Nat) (h : ∀ c ∈ cs, ¬ (c.output.start.val ≤ j ∧ j < c.output.end.val)) :
    placed cs m j = m j := by
  induction cs generalizing m with
  | nil => rfl
  | cons c cs ih =>
    rw [placed,List.foldl_cons]
    refine (ih _ fun x hx => h x (List.mem_cons_of_mem _ hx)).trans ?_
    exact ite_eq_right (h c List.mem_cons_self)

private theorem written_outside (ws : List ValidatedWrite) (m : Image) (j : Nat) (h : ∀ w ∈ ws, ¬ (w.output.start.val ≤ j ∧ j < w.output.end.val)) :
    written ws m j = m j := by
  induction ws generalizing m with
  | nil => rfl
  | cons c cs ih =>
    rw [written,List.foldl_cons]
    refine (ih _ fun x hx => h x (List.mem_cons_of_mem _ hx)).trans ?_
    exact ite_eq_right (h c List.mem_cons_self)

private theorem placed_same (cs : List ValidatedCopy) (m m' : Image) (j : Nat) (h : m j = m' j) : placed cs m j = placed cs m' j := by
  induction cs generalizing m m' with
  | nil => exact h
  | cons c cs ih =>
    rw [placed,List.foldl_cons,placed,List.foldl_cons]
    exact ih _ _ (by unfold copied; rw [h])

private theorem written_same (ws : List ValidatedWrite) (m m' : Image) (j : Nat) (h : m j = m' j) : written ws m j = written ws m' j := by
  induction ws generalizing m m' with
  | nil => exact h
  | cons c cs ih =>
    rw [written,List.foldl_cons,written,List.foldl_cons]
    exact ih _ _ (by unfold copied; rw [h])

private theorem does_same (op : ValidatedPatchOperation) (m m' : Image) (j : Nat) (h : m j = m' j) : does op m j = does op m' j := by
  cases op with
  | CodeRewrites => exact h
  | Window p => simp only [does,h]
  | Gaps p => simp only [does,zeroed,placed_same _ m m' j h]
  | FieldWrite w => simp only [does,copied,h]
  | Resize p => exact written_same _ _ _ _ (by simp only [zeroed,copied,h])

/-- The range that the index holds for an operation covers every byte that it changes. -/
theorem written_exact (op : ValidatedPatchOperation) (fits : Fits op) :
    (∃ o, preview.written op = ok o ∧ (o.map fun r => (r.start.val,r.end.val)) = reach op) ∧
      ∀ m j, ¬ At op j → does op m j = m j := by
  refine ⟨?_,fun m j no => ?_⟩
  · cases op with
    | CodeRewrites => exact ⟨none,rfl,rfl⟩
    | Window p => exact ⟨some ⟨p.slot.start,p.slot.end⟩,by simp [preview.written,ValidatedWindowPatch.impl.slot,ValidatedGapsPatch.impl.slot,ValidatedResizePatch.impl.slot,ValidatedRange.as_range],rfl⟩
    | Gaps p => exact ⟨some ⟨p.slot.start,p.slot.end⟩,by simp [preview.written,ValidatedWindowPatch.impl.slot,ValidatedGapsPatch.impl.slot,ValidatedResizePatch.impl.slot,ValidatedRange.as_range],rfl⟩
    | FieldWrite w => exact ⟨some ⟨w.output.start,w.output.end⟩,by simp [preview.written,ValidatedWrite.impl.output,ValidatedRange.as_range],rfl⟩
    | Resize p => exact ⟨some ⟨p.slot.start,p.slot.end⟩,by simp [preview.written,ValidatedWindowPatch.impl.slot,ValidatedGapsPatch.impl.slot,ValidatedResizePatch.impl.slot,ValidatedRange.as_range],rfl⟩
  cases op with
  | CodeRewrites => rfl
  | Window p =>
    have no : ¬ (p.slot.start.val ≤ j ∧ j < p.slot.end.val) := fun h => no ⟨_,rfl,h⟩
    obtain ⟨⟨_,fine⟩,a,b⟩ := fits
    have := fine.order
    simp only [does]
    rw [ite_eq_right (by omega),ite_eq_right (fun h => no ⟨by omega,by omega⟩)]
  | Gaps p =>
    have no : ¬ (p.slot.start.val ≤ j ∧ j < p.slot.end.val) := fun h => no ⟨_,rfl,h⟩
    obtain ⟨a,b,c⟩ := fits
    simp only [does,zeroed]
    rw [ite_eq_right (by omega)]
    exact placed_outside _ _ _ fun x hx h => no (by have := c x hx; omega)
  | FieldWrite w => exact ite_eq_right fun h => no ⟨_,rfl,h⟩
  | Resize p =>
    have no : ¬ (p.slot.start.val ≤ j ∧ j < p.slot.end.val) := fun h => no ⟨_,rfl,h⟩
    obtain ⟨a,b,c,_,d⟩ := fits
    refine (written_outside _ _ _ fun x hx h => no (by have := d x hx; omega)).trans ?_
    rw [zeroed,ite_eq_right (by omega),copied,ite_eq_right (by omega)]

private theorem replay_exact (self : preview.Preview) (r : Range) (le : r.start.val ≤ r.end.val) (id : Std.Usize) (lt : id.val < self.operations.val.length)
    (fits : Fits self.operations.val[id.val]) (plain : Plain self.executable.val self.operations.val[id.val]) (bytes : Slice Std.U8) (m : Image)
    (view : Views r m bytes.val) :
    ∃ out, preview.Preview.replay self r bytes id = ok (.Ok (),out) ∧ Views r (does self.operations.val[id.val] m) out.val := by
  have get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ValidatedPatchOperation) self.operations id = ok self.operations.val[id.val] := by
    have e : self.operations.slice.val[id.val]? = some self.operations.val[id.val] := List.getElem?_eq_getElem lt
    simp [alloc.vec.Vec.index,Slice.index_usize,e]
  unfold preview.Preview.replay
  simp only [get,bind_ok]
  generalize self.operations.val[id.val] = op at fits plain
  cases op with
  | CodeRewrites => exact ⟨bytes,rfl,view⟩
  | Window p =>
    obtain ⟨⟨l,fine⟩,a,b⟩ := fits
    obtain ⟨g,out,near,gaps,v⟩ := window_exact p l fine r le bytes m view
    obtain ⟨out',fill,v'⟩ := fill_exact self r ⟨p.output.end,p.slot.end⟩ out _ v plain
    refine ⟨out',?_,views_same v' fun j _ _ => ?_⟩
    · simp only [near,gaps,ValidatedWindowPatch.impl.output,ValidatedWindowPatch.impl.slot,ValidatedRange.impl.end,fill,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
    · simp only [zeroed,does,around,kept fine.shows]
  | Gaps p =>
    obtain ⟨a,b,c⟩ := fits
    obtain ⟨out,copies,v⟩ := copies_exact r (alloc.vec.Vec.deref p.copies) (fun x hx => (c x (by simpa [alloc.vec.Vec.deref] using hx)).1) bytes m view
    obtain ⟨out',fill,v'⟩ := fill_exact self r ⟨p.output.end,p.slot.end⟩ out _ v plain
    refine ⟨out',?_,views_same v' fun j _ _ => ?_⟩
    · simp only [copies,ValidatedGapsPatch.impl.copies,ValidatedGapsPatch.impl.output,ValidatedGapsPatch.impl.slot,ValidatedRange.impl.end,fill,bind_ok,
        uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · simp [does,alloc.vec.Vec.deref]
  | FieldWrite w =>
    obtain ⟨s,run,sv,sl⟩ := bytes_exact w fits
    obtain ⟨out,step,v⟩ := overlay_exact r ⟨w.output.start,w.output.end⟩ bytes s m view fits.1 sl
    refine ⟨out,?_,by rw [does,← sv]; exact v⟩
    simp only [ValidatedWrite.impl.output,ValidatedRange.as_range,run,step,bind_ok]
  | Resize p =>
    obtain ⟨a,b,c,d,e⟩ := fits
    obtain ⟨out,step,v⟩ := overlay_exact r ⟨p.output.start,p.output.end⟩ bytes p.input m view b d
    obtain ⟨out',fill,v'⟩ := fill_exact self r ⟨p.output.end,p.slot.end⟩ out _ v plain
    obtain ⟨last,writes,v''⟩ := writes_exact r (alloc.vec.Vec.deref p.writes) (fun x hx => (e x (by simpa [alloc.vec.Vec.deref] using hx)).1) out' _ v'
    refine ⟨last,?_,views_same v'' fun j _ _ => ?_⟩
    · simp only [step,ValidatedResizePatch.impl.input,ValidatedResizePatch.impl.output,ValidatedResizePatch.impl.slot,ValidatedResizePatch.impl.writes,
        ValidatedRange.as_range,ValidatedRange.impl.end,fill,writes,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · simp [does,alloc.vec.Vec.deref]

/-- The image after every operation, in order. -/
noncomputable def patched (ops : List ValidatedPatchOperation) (m : Image) : Image := ops.foldl (fun m op => does op m) m

/-- What a search of the index finds: the operations that can write a byte of the range, once each and in order. `RangeTree.overlapping`
proves this of `Index::overlapping` for any entries. -/
def Finds (index : Option bald_range_index.Index) (ops : List ValidatedPatchOperation) (r : Range) : Prop :=
  ∀ x ∈ index, ∃ hits, bald_range_index.Index.overlapping x r = ok hits ∧ hits.val.Pairwise (fun a b => a.val < b.val) ∧
    ∀ id : Std.Usize, id ∈ hits.val ↔ ∃ h : id.val < ops.length, ∃ j, At ops[id.val] j ∧ r.start.val ≤ j ∧ j < r.end.val

abbrev step := bald_range_index.Matches.Insts.CoreIterTraitsIteratorIteratorUsize.next

/-- The iterator gives these operations. -/
inductive Lists : bald_range_index.Matches → List Std.Usize → Prop
  | nil {s t} : step s = ok (none,t) → Lists s []
  | cons {s t x xs} : step s = ok (some x,t) → Lists t xs → Lists s (x :: xs)

private theorem lists_all {it : Range} {xs : List Std.Usize}
    (h : (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize).Yields it xs) : Lists (.All it) xs := by
  induction h with
  | @nil it t stop =>
    refine .nil (t := .All t) ?_
    unfold step bald_range_index.Matches.Insts.CoreIterTraitsIteratorIteratorUsize.next
    exact (Straight.pass stop _).trans rfl
  | @cons it t x xs next _ ih =>
    refine .cons (t := .All t) ?_ ih
    unfold step bald_range_index.Matches.Insts.CoreIterTraitsIteratorIteratorUsize.next
    exact (Straight.pass next _).trans rfl

private theorem lists_some {it : alloc.vec.into_iter.IntoIter Std.Usize} {xs : List Std.Usize}
    (h : (core.iter.traits.iterator.IteratorVecIntoIter Std.Usize).Yields it xs) : Lists (.Selected it) xs := by
  induction h with
  | @nil it t stop =>
    refine .nil (t := .Selected t) ?_
    unfold step bald_range_index.Matches.Insts.CoreIterTraitsIteratorIteratorUsize.next
    exact (Straight.pass stop _).trans rfl
  | @cons it t x xs next _ ih =>
    refine .cons (t := .Selected t) ?_ ih
    unfold step bald_range_index.Matches.Insts.CoreIterTraitsIteratorIteratorUsize.next
    exact (Straight.pass next _).trans rfl

/-- Operation `id`, if there is one. -/
noncomputable def turn (ops : List ValidatedPatchOperation) (m : Image) (id : Std.Usize) : Image :=
  match ops[id.val]? with
  | some op => does op m
  | none => m

/-- Skipping the operations that cannot write byte `j` changes nothing there. -/
private theorem skip (ops : List ValidatedPatchOperation) (fits : ∀ op ∈ ops, Fits op) (j : Nat) : ∀ (n i : Nat) (ids : List Std.Usize) (m m' : Image),
    i + n = ops.length → ids.Pairwise (fun a b => a.val < b.val) → (∀ id ∈ ids, i ≤ id.val ∧ id.val < ops.length) →
    (∀ (k : Nat) (h : k < ops.length), i ≤ k → At ops[k] j → ∃ id ∈ ids, id.val = k) → m j = m' j →
    (ids.foldl (turn ops) m) j = patched (ops.drop i) m' j := by
  intro n
  induction n with
  | zero =>
    intro i ids m m' whole _ within _ same
    have : ids = [] := List.eq_nil_iff_forall_not_mem.mpr fun id h => by have := within id h; omega
    rw [this,List.drop_eq_nil_of_le (by omega)]
    exact same
  | succ n ih =>
    intro i ids m m' whole order within all same
    have lt : i < ops.length := by omega
    rw [List.drop_eq_getElem_cons lt]
    change _ = patched (ops.drop (i + 1)) (does ops[i] m') j
    by_cases here : ∃ id ∈ ids, id.val = i
    · obtain ⟨id,mem,is⟩ := here
      cases ids with
      | nil => simp at mem
      | cons x rest =>
        have order' := List.pairwise_cons.mp order
        have isx : x.val = i := by
          rcases List.mem_cons.mp mem with rfl | mem
          · exact is
          · have := order'.1 id mem
            have := (within x List.mem_cons_self).1
            omega
        rw [List.foldl_cons]
        refine ih (i + 1) rest _ _ (by omega) order'.2 (fun y hy => ?_) (fun k h le at_ => ?_) ?_
        · have := order'.1 y hy
          exact ⟨by omega,(within y (List.mem_cons_of_mem _ hy)).2⟩
        · obtain ⟨y,hy,e⟩ := all k h (by omega) at_
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · exact ⟨y,hy,e⟩
        · unfold turn
          rw [isx,List.getElem?_eq_getElem lt]
          exact does_same _ _ _ _ same
    · refine ih (i + 1) ids _ _ (by omega) order (fun y hy => ?_) (fun k h le at_ => all k h (by omega) at_) ?_
      · have := within y hy
        have : y.val ≠ i := fun e => here ⟨y,hy,e⟩
        omega
      · rw [(written_exact ops[i] (fits _ (List.getElem_mem lt))).2 m' j fun h => here (all i lt (Nat.le_refl _) h)]
        exact same

private theorem loop_exact (self : preview.Preview) (r : Range) (le : r.start.val ≤ r.end.val) (fits : ∀ op ∈ self.operations.val, Fits op)
    (plain : ∀ op ∈ self.operations.val, Plain self.executable.val op) {it : bald_range_index.Matches} {ids : List Std.Usize} (lists : Lists it ids)
    (within : ∀ id ∈ ids, id.val < self.operations.val.length) (bytes : alloc.vec.Vec Std.U8) (m : Image) (view : Views r m bytes.val) :
    ∃ out, preview.Preview.read_loop self it self.length self.operations self.index self.arch self.lld self.executable r.start r.end bytes =
      ok (some out) ∧ Views r (ids.foldl (turn self.operations.val) m) out.val := by
  induction lists generalizing bytes m with
  | @nil it t stop =>
    refine ⟨bytes,?_,view⟩
    have stop : bald_range_index.Matches.Insts.CoreIterTraitsIteratorIteratorUsize.next it = ok (none,t) := stop
    rw [preview.Preview.read_loop,loop.eq_def]
    simp only [preview.Preview.read_loop.body,stop,bind_ok,uncurry]
  | @cons it t id ids next _ ih =>
    have next : bald_range_index.Matches.Insts.CoreIterTraitsIteratorIteratorUsize.next it = ok (some id,t) := next
    have lt := within id List.mem_cons_self
    obtain ⟨mid,run,view'⟩ := replay_exact self r le id lt (fits _ (List.getElem_mem lt)) (plain _ (List.getElem_mem lt)) bytes.slice m view
    obtain ⟨out,rest,is⟩ := ih (fun x hx => within x (List.mem_cons_of_mem _ hx)) ⟨mid⟩ (turn self.operations.val m id) (by
      unfold turn
      rw [List.getElem?_eq_getElem lt]
      exact view')
    refine ⟨out,?_,is⟩
    rw [preview.Preview.read_loop,again (y := (t,⟨mid⟩)) (by
      simp only [preview.Preview.read_loop.body,next,bind_ok,uncurry,lift,alloc.vec.Vec.deref_mut,run,core.result.Result.ok,core.option.Try.branch])]
    exact rest

/-- A read gives the bytes that the operations leave in the range, whichever of them the index skips. -/
theorem read_exact (self : preview.Preview) (r : Range) (size : self.length.val = self.image.val.length) (le : r.start.val ≤ r.end.val)
    (inside : r.end.val ≤ self.length.val) (fits : ∀ op ∈ self.operations.val, Fits op) (plain : ∀ op ∈ self.operations.val, Plain self.executable.val op)
    (finds : Finds self.index self.operations.val r) :
    ∃ out, preview.Preview.read self r = ok (some out) ∧ Views r (patched self.operations.val (self.image.val[·]?)) out.val := by
  have spec := core.num.checked_sub_UScalar_bv_spec r.end r.start
  obtain ⟨n,sub,isn⟩ : ∃ n, Usize.checked_sub r.end r.start = some n ∧ n.val = r.end.val - r.start.val := by
    change ∃ n, core.num.checked_sub_UScalar r.end r.start = some n ∧ _
    cases h : core.num.checked_sub_UScalar r.end r.start with
    | none => rw [h] at spec; simp only at spec; omega
    | some n => rw [h] at spec; simp only at spec; exact ⟨n,rfl,by omega⟩
  obtain ⟨zeros,make,isz,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU8 0#u8 n (by simp))
  have isz : zeros.slice.val = List.replicate n.val 0#u8 := isz
  obtain ⟨first,copy,view⟩ := overlay_exact r ⟨0#usize,self.image.len⟩ zeros.slice self.image (fun _ => some 0#u8)
    ⟨by rw [isz]; simp [isn],fun j a b => by rw [isz,List.getElem?_replicate,ite_eq_left (by omega)]⟩ (by simp) (by simp)
  have view : Views r (self.image.val[·]?) first.val := views_same view fun j a b => by
    rw [copied,ite_eq_left ⟨by simp,by simp; omega⟩]; simp
  -- The operations that the loop runs.
  obtain ⟨it,ids,select,lists,order,within,all⟩ : ∃ it ids, preview.Preview.selected self r = ok it ∧ Lists it ids ∧
      ids.Pairwise (fun a b => a.val < b.val) ∧ (∀ id ∈ ids, id.val < self.operations.val.length) ∧
      ∀ (k : Nat) (h : k < self.operations.val.length), (∃ j, At self.operations.val[k] j ∧ r.start.val ≤ j ∧ j < r.end.val) → ∃ id ∈ ids, id.val = k := by
    have top := self.operations.property
    unfold preview.Preview.selected
    cases index : self.index with
    | none =>
      obtain ⟨ids,walk,are⟩ := core.iter.traits.iterator.Iterator.Yields.range 0#usize (alloc.vec.Vec.len self.operations)
      have are : ids.map (·.val) = List.range' 0 self.operations.val.length := by simpa using are
      have mem (k : Nat) : (∃ id ∈ ids, id.val = k) ↔ k < self.operations.val.length := by
        have : k ∈ ids.map (·.val) ↔ 0 ≤ k ∧ k < 0 + self.operations.val.length := by rw [are,List.mem_range'_1]
        simpa using this
      refine ⟨_,ids,rfl,lists_all walk,?_,fun id h => (mem id.val).mp ⟨id,h,rfl⟩,fun k h _ => (mem k).mpr h⟩
      have : (ids.map (·.val)).Pairwise (· < ·) := by rw [are]; exact List.pairwise_lt_range'
      exact List.pairwise_map.mp this
    | some x =>
      obtain ⟨hits,run,order,mem⟩ := finds x (by rw [index]; rfl)
      refine ⟨.Selected hits,hits.val,?_,lists_some (core.iter.traits.iterator.Iterator.Yields.ofVec hits),order,fun id h => ((mem id).mp h).1,fun k h some_ => ?_⟩
      · have same : core.ops.range.CloneRange.clone core.clone.CloneUsize r = ok r := by simp [core.ops.range.CloneRange.clone]
        exact (Straight.pass same _).trans ((Straight.pass run _).trans (Straight.pass (x := hits) rfl _))
      · let id := UScalar.ofNatCore (ty := .Usize) k (by scalar_tac)
        exact ⟨id,(mem id).mpr ⟨h,some_⟩,rfl⟩
  obtain ⟨out,run,is⟩ := loop_exact self r le fits plain lists within ⟨first⟩ _ view
  refine ⟨out,?_,views_same is fun j a b => ?_⟩
  · unfold preview.Preview.read
    rw [ite_eq_right (show ¬ r.end > self.length by change ¬ self.length.val < r.end.val; omega)]
    simp only [sub,make,copy,select,lift,bind_ok,uncurry,core.option.Try.branch,alloc.vec.Vec.deref_mut]
    exact run
  · have := skip self.operations.val fits j _ 0 ids (self.image.val[·]?) (self.image.val[·]?) (Nat.zero_add _) order (fun id h => ⟨Nat.zero_le _,within id h⟩)
      (fun k h _ at_ => all k h ⟨j,at_,a,b⟩) rfl
    exact this

/-- A range that ends past the image or before its start has no bytes. -/
theorem refused (self : preview.Preview) (r : Range) (h : self.length.val < r.end.val ∨ r.end.val < r.start.val) :
    preview.Preview.read self r = ok none := by
  unfold preview.Preview.read
  by_cases past : self.length.val < r.end.val
  · exact ite_eq_left (show r.end > self.length from past)
  rw [ite_eq_right (show ¬ r.end > self.length from past)]
  have spec := core.num.checked_sub_UScalar_bv_spec r.end r.start
  have sub : Usize.checked_sub r.end r.start = none := by
    change core.num.checked_sub_UScalar r.end r.start = none
    cases h' : core.num.checked_sub_UScalar r.end r.start with
    | none => rfl
    | some n => rw [h'] at spec; simp only at spec; omega
  simp [sub,lift]

#print axioms written_exact
#print axioms read_exact
#print axioms refused
end PreviewRead
