import StringTail
import TailBytes
import ParLaws

/-! Names are sorted by their bytes from the last one back. The comparison is an order, so that sorting gives back the same names. -/
open Aeneas Aeneas.Std Result ControlFlow bald_string_tail TailOrder
namespace StringTailOrder
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The word which the comparison reads from the end of some bytes. -/
theorem word_run (s : Slice Std.U8) :
    ∃ a : Std.Array Std.U8 8#usize,
      last_word s = ok (core.num.U64.from_le_bytes a) ∧
      a.val.reverse = pad 8 s.val.reverse := by
  have isi : (core.num.Usize.saturating_sub (Slice.len s) 8#usize).val = s.val.length - 8 := by
    exact saturate _ _
  obtain ⟨t,cut,ist⟩ := Stub.tail s (core.num.Usize.saturating_sub (Slice.len s) 8#usize) (by omega)
  rw [isi] at ist
  have len : t.val.length = min s.val.length 8 := by rw [ist,List.length_drop]; omega
  obtain ⟨i,sub,wsub,is⟩ := Straight.minusSize 8#usize (Slice.len t) (by simp; omega)
  have is : i.val = 8 - t.val.length := by simpa using is
  obtain ⟨u,back,open_,copy,filled⟩ := fill t i (by omega)
  refine ⟨back t,?_,?_⟩
  · rw [last_word]
    simp only [lift,bind_ok]
    refine (Straight.pass cut _).trans ?_
    simp only [sub,wsub,bind_ok]
    refine (Straight.pass open_ _).trans ?_
    exact (Straight.pass copy _).trans rfl
  · rw [filled,is,ist,← tail_pad,show 8 - (s.val.drop (s.val.length - 8)).length = 8 - s.val.length by simp; omega]

/-- The comparison is the dictionary order of the reversed names, whatever their lengths. -/
theorem reversed (a b : Slice Std.U8) (ha : Name a.val) (hb : Name b.val) :
    reversed_cmp a b = ok (lex a.val.reverse b.val.reverse) := by
  suffices ∀ n (a b : Slice Std.U8), Name a.val → Name b.val → a.val.length ≤ n →
      reversed_cmp_loop a b = ok (lex a.val.reverse b.val.reverse) from this _ a b ha hb (Nat.le_refl _)
  have ends (a b : Slice Std.U8) (ha : Name a.val) (hb : Name b.val) (short_ : a.val.length < 8 ∨ b.val.length < 8) :
      reversed_cmp_loop a b = ok (lex a.val.reverse b.val.reverse) := by
    obtain ⟨u,runu,isu⟩ := word_run a
    obtain ⟨v,runv,isv⟩ := word_run b
    have total : core.cmp.Ordering.then_with reversed_cmp.closure.Insts.CoreOpsFunctionFnOnceTupleOrdering
        (core.cmp.impls.OrdU64.cmp (core.num.U64.from_le_bytes u) (core.num.U64.from_le_bytes v)) (a,b) =
        ok (lex a.val.reverse b.val.reverse) := by
      rw [words,isu,isv,← short 8 _ _ ha.reverse hb.reverse (by simpa using short_)]
      simp only [List.length_reverse]
      cases lex (pad 8 a.val.reverse) (pad 8 b.val.reverse) <;> rfl
    have body : reversed_cmp_loop.body a b = ok (done (lex a.val.reverse b.val.reverse)) := by
      rw [reversed_cmp_loop.body]
      simp only [core.slice.Slice.split_last_chunk]
      by_cases la : (8#usize).val ≤ a.val.length
      · have lb : ¬ (8#usize).val ≤ b.val.length := by simp at la ⊢; omega
        simp only [la,lb,dite_eq_left,dite_eq_right,bind_ok,runu,runv,lift,total,not_false_eq_true,uncurry]
      · by_cases lb : (8#usize).val ≤ b.val.length <;>
          simp only [la,lb,dite_eq_left,dite_eq_right,bind_ok,runu,runv,lift,total,not_false_eq_true]
    rw [reversed_cmp_loop,loop.eq_def]
    simp only [body,bind_ok]
  intro n
  induction n with
  | zero => intro a b ha hb h; exact ends a b ha hb (by omega)
  | succ n ih =>
    intro a b ha hb h
    by_cases short_ : a.val.length < 8 ∨ b.val.length < 8
    · exact ends a b ha hb short_
    · have la : (8#usize).val ≤ a.val.length := by simp; omega
      have lb : (8#usize).val ≤ b.val.length := by simp; omega
      have cut (l : Bytes) : l.reverse = (l.drop (l.length - 8)).reverse ++ (l.take (l.length - 8)).reverse := by
        rw [← List.reverse_append,List.take_append_drop]
      let ra : Slice Std.U8 := .from (a.val.take (a.val.length - (8#usize).val)) (by simp; scalar_tac)
      let rb : Slice Std.U8 := .from (b.val.take (b.val.length - (8#usize).val)) (by simp; scalar_tac)
      let ca : Std.Array Std.U8 8#usize := .from (a.val.drop (a.val.length - (8#usize).val)) (by simp; omega)
      let cb : Std.Array Std.U8 8#usize := .from (b.val.drop (b.val.length - (8#usize).val)) (by simp; omega)
      have isra : ra.val = a.val.take (a.val.length - 8) := by simp [ra]
      have isrb : rb.val = b.val.take (b.val.length - 8) := by simp [rb]
      have isca : ca.val = a.val.drop (a.val.length - 8) := by simp [ca]
      have iscb : cb.val = b.val.drop (b.val.length - 8) := by simp [cb]
      have rest := ih ra rb (fun x m => ha x (List.mem_of_mem_take (isra ▸ m))) (fun x m => hb x (List.mem_of_mem_take (isrb ▸ m)))
        (by rw [isra,List.length_take]; simp at la; omega)
      have whole : lex a.val.reverse b.val.reverse = (lex ca.val.reverse cb.val.reverse).then (lex ra.val.reverse rb.val.reverse) := by
        rw [cut a.val,cut b.val,lex_append _ _ _ _ (by simp at la lb ⊢; omega),isra,isrb,isca,iscb]
      have body : reversed_cmp_loop.body a b = ok (match lex ca.val.reverse cb.val.reverse with
          | .lt => done .lt | .eq => cont (ra,rb) | .gt => done .gt) := by
        rw [reversed_cmp_loop.body]
        simp only [core.slice.Slice.split_last_chunk,la,lb,dite_eq_left,bind_ok,uncurry,lift]
        change (match core.cmp.impls.OrdU64.cmp (core.num.U64.from_le_bytes ca) (core.num.U64.from_le_bytes cb) with
          | .lt => _ | .eq => _ | .gt => _) = _
        rw [words]
        cases lex ca.val.reverse cb.val.reverse <;> rfl
      rw [reversed_cmp_loop,loop.eq_def]
      simp only [body,bind_ok]
      rw [whole]
      cases lex ca.val.reverse cb.val.reverse with
      | lt => rfl
      | gt => rfl
      | eq => exact rest

/-! ## It is an order -/

theorem lex_swap (u v : Bytes) : lex v u = (lex u v).swap := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons x xs ih =>
    cases v with
    | nil => rfl
    | cons y ys => simp only [lex, ih ys, Ordering.swap_then, Nat.compare_swap]

/-- `v` is not after `w`, and `u` not after `v`. -/
theorem lex_trans (u v w : Bytes) (a : lex u v ≠ .gt) (b : lex v w ≠ .gt) : lex u w ≠ .gt := by
  induction u generalizing v w with
  | nil => cases w <;> simp [lex]
  | cons x xs ih =>
    cases v with
    | nil => simp [lex] at a
    | cons y ys =>
      cases w with
      | nil => simp [lex] at b
      | cons z zs =>
        have := ih ys zs
        simp only [lex] at a b ⊢
        rcases Nat.lt_trichotomy x.val y.val with h | h | h <;> rcases Nat.lt_trichotomy y.val z.val with k | k | k <;>
          simp_all [Nat.compare_eq_lt.mpr, Nat.compare_eq_gt.mpr, Nat.compare_eq_eq.mpr, Ordering.then]
        all_goals first
          | (rw [Nat.compare_eq_lt.mpr (by omega)]; simp)
          | skip

abbrev Key := Std.U64 × Std.U32

/-- The entry has the last bytes of its name. -/
def Valid (names : Slice (Slice Std.U8)) (k : Key) : Prop :=
  ∃ (n : Slice Std.U8) (a : Std.Array Std.U8 8#usize), names.val[k.2.val]? = some n ∧ Name n.val ∧ k.1 = core.num.U64.from_le_bytes a ∧
    a.val.reverse = pad 8 n.val.reverse

def name_ (names : Slice (Slice Std.U8)) (k : Key) : Bytes := ((names.val[k.2.val]?).map (·.val)).getD []

/-- A name without its last eight bytes. -/
theorem front_ok (names : Slice (Slice Std.U8)) (i : Std.U32) (n : Slice Std.U8) (h : names.val[i.val]? = some n) :
    ∃ r, lay_out.closure.closure.Insts.CoreOpsFunctionFnTupleU32Shared7SliceU8.call names i = ok r ∧
      r.val.reverse = n.val.reverse.drop 8 := by
  have wide : (UScalar.cast .Usize i).val = i.val := enlarge i
  have get : Slice.index_usize names (UScalar.cast .Usize i) = ok n := by
    unfold Slice.index_usize
    have : names[UScalar.cast .Usize i]? = some n := by simpa [wide] using h
    rw [this]
  let k := core.num.Usize.saturating_sub (Slice.len n) 8#usize
  have k_ : k.val = n.val.length-8 := saturate _ _
  obtain ⟨r, cut, r_⟩ : ∃ r, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) n ⟨k⟩ = ok r ∧ r.val = n.val.take k.val := by
    have le : k ≤ n.length := by
      show k.val ≤ n.val.length
      omega
    refine ⟨.from (n.val.slice 0 k.val) (by have := n.property; simp only [List.slice, List.drop_zero, List.length_take]; omega), ?_, ?_⟩
    · show core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨k⟩ n = _
      unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
      rw [ite_eq_left le]
    · simp [List.slice]
  refine ⟨r, ?_, ?_⟩
  · simp only [lay_out.closure.closure.Insts.CoreOpsFunctionFnTupleU32Shared7SliceU8.call, lift, bind_ok]
    refine (Straight.pass get _).trans ?_
    exact cut
  · rw [r_, k_, List.drop_reverse]

theorem compared (names : Slice (Slice Std.U8)) (a b : Key) (ha : Valid names a) (hb : Valid names b) :
    lay_out.closure.Insts.CoreOpsFunctionFnPairShared5PairU64U32Shared6PairU64U32Ordering.call names (a, b) =
      ok (lex (name_ names b).reverse (name_ names a).reverse) := by
  obtain ⟨n, u, hn, nn, isu, revu⟩ := ha
  obtain ⟨m, v, hm, nm, isv, revv⟩ := hb
  have an : name_ names a = n.val := by simp [name_, hn]
  have bm : name_ names b = m.val := by simp [name_, hm]
  obtain ⟨r, front, isr⟩ := front_ok names a.2 n hn
  obtain ⟨q, front', isq⟩ := front_ok names b.2 m hm
  have sub (l : Slice Std.U8) (r : Slice Std.U8) (h : r.val.reverse = l.val.reverse.drop 8) (n : Name l.val) : Name r.val := by
    intro x m
    have := List.mem_reverse.mpr m
    rw [h] at this
    exact n x (List.mem_reverse.mp (List.mem_of_mem_drop this))
  have rest : lay_out.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleOrdering.call_once (names, b, a) () =
      ok (lex q.val.reverse r.val.reverse) := by
    simp only [lay_out.closure.closure_1.Insts.CoreOpsFunctionFnOnceTupleOrdering.call_once, uncurry]
    refine (Straight.pass front' _).trans ?_
    refine (Straight.pass front _).trans ?_
    exact reversed q r (sub m q isq nm) (sub n r isr nn)
  simp only [lay_out.closure.Insts.CoreOpsFunctionFnPairShared5PairU64U32Shared6PairU64U32Ordering.call, uncurry, lift, bind_ok]
  rw [an, bm, isu, isv, words, revu, revv, ← split 8 _ _ nm.reverse nn.reverse, ← isr, ← isq]
  cases lex (pad 8 m.val.reverse) (pad 8 n.val.reverse) with
  | lt => rfl
  | gt => rfl
  | eq => exact rest

theorem ordered (names : Slice (Slice Std.U8)) (keys : List Key) (all : ∀ k ∈ keys, Valid names k)
    (cmp : Key → Key → Result Ordering)
    (is : ∀ a b, cmp a b = lay_out.closure.Insts.CoreOpsFunctionFnPairShared5PairU64U32Shared6PairU64U32Ordering.call names (a, b)) :
    bald_par.sort.Order cmp keys (fun a b => lex (name_ names b).reverse (name_ names a).reverse = .lt) := by
  refine ⟨fun a ha b hb => ⟨_, (is a b).trans (compared names a b (all a ha) (all b hb)), by simp⟩, ?_, ?_⟩
  · intro a _ b _ h
    rw [decide_eq_true_eq] at h
    rw [decide_eq_false_iff_not, lex_swap, h]
    simp
  · intro a _ b _ c _ h k
    rw [decide_eq_false_iff_not] at h k ⊢
    -- `lex b a`, `lex c b` are not `lt`, so their swaps are not `gt`.
    have turn (u v : Bytes) : lex u v ≠ .lt ↔ lex v u ≠ .gt := by
      rw [lex_swap u v]
      cases lex u v <;> simp
    rw [← ne_eq, turn] at h k ⊢
    first
      | exact lex_trans _ _ _ h k
      | exact lex_trans _ _ _ k h

#print axioms ordered
end StringTailOrder
