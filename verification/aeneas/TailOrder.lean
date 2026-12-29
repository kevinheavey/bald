import TailBytes
import CoffTailMerge

/-! Names compare from their last byte back, eight bytes at a time. -/
open Aeneas Aeneas.Std Result ControlFlow bald_coff_tail_merge
namespace TailOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The word which the comparison reads from the end of some bytes. -/
theorem word_run (s : Slice Std.U8) :
    ∃ a : Std.Array Std.U8 8#usize,
      reversed_cmp.closure.Insts.CoreOpsFunctionFnTupleShared2SliceU8U64.call () s = ok (core.num.U64.from_le_bytes a) ∧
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
  · rw [reversed_cmp.closure.Insts.CoreOpsFunctionFnTupleShared2SliceU8U64.call]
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
    have total : core.cmp.Ordering.then_with reversed_cmp.closure_1.Insts.CoreOpsFunctionFnOnceTupleOrdering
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

/-- A name's place in the input, with the word which orders its end. -/
abbrev Entry := Std.U64 × Std.U32 × Std.U32 × Std.U32

/-- The name of an entry. -/
def text (bytes : Bytes) (e : Entry) : Bytes := (bytes.drop e.2.1.val).take e.2.2.1.val

/-- An entry lies in the input and carries its own word. -/
def Valid (bytes : Bytes) (e : Entry) : Prop :=
  e.2.1.val + e.2.2.1.val ≤ bytes.length ∧
  ∃ a : Std.Array Std.U8 8#usize, e.1 = core.num.U64.from_le_bytes a ∧ a.val.reverse = pad 8 (text bytes e).reverse

/-- The entry made for a name of the input is valid. -/
theorem keyed (bytes : Bytes) (n : Slice Std.U8) (at_ id : Std.Usize) (place : (bytes.drop at_.val).take n.val.length = n.val)
    (fits : at_.val + n.val.length ≤ bytes.length) (small : bytes.length < 2 ^ 32) :
    ∃ e, name_key n at_ id = ok e ∧ Valid bytes e ∧ text bytes e = n.val ∧ e.2.2.2 = UScalar.cast .U32 id := by
  let kept : Std.Usize := core.cmp.impls.OrdUsize.min (Slice.len n) 8#usize
  have isk : kept.val = min n.val.length 8 := by
    simp only [kept,core.cmp.impls.OrdUsize.min]
    split_ifs with h
    · have : (8 : Nat) < n.val.length := by simpa using h
      simp; omega
    · have : ¬ (8 : Nat) < n.val.length := by simpa using h
      simp; omega
  obtain ⟨i,sub,wsub,is⟩ := Straight.minusSize 8#usize kept (by simp; omega)
  obtain ⟨j,sub',wsub',js⟩ := Straight.minusSize (Slice.len n) kept (by simp; omega)
  have is : i.val = 8 - kept.val := by simpa using is
  have js : j.val = n.val.length - kept.val := by simpa using js
  obtain ⟨t,cut,ist⟩ := Stub.tail n j (by omega)
  have len : t.val.length = kept.val := by rw [ist,List.length_drop]; omega
  obtain ⟨u,back,open_,copy,filled⟩ := fill t i (by omega)
  have there : text bytes (core.num.U64.from_le_bytes (back t),UScalar.cast .U32 at_,UScalar.cast .U32 (Slice.len n),
      UScalar.cast .U32 id) = n.val := by
    have : (UScalar.cast .U32 (Slice.len n)).val = n.val.length := narrow _ (by simp; omega)
    simp only [text,narrow at_ (by omega),this,place]
  refine ⟨_,?_,⟨?_,back t,rfl,?_⟩,there,rfl⟩
  · rw [name_key]
    simp only [lift,bind_ok]
    simp only [show core.cmp.impls.OrdUsize.min (Slice.len n) 8#usize = kept from rfl,sub,wsub,sub',wsub',bind_ok]
    refine (Straight.pass open_ _).trans ?_
    refine (Straight.pass cut _).trans ?_
    exact (Straight.pass copy _).trans rfl
  · change (UScalar.cast .U32 at_).val + (UScalar.cast .U32 (Slice.len n)).val ≤ _
    rw [narrow at_ (by omega),narrow _ (by simp; omega)]; simpa using fits
  · rw [there,filled,ist,← tail_pad]
    congr 2
    · congr 1; omega
    · congr 1; omega

/-- Entries sort by their reversed names, the greatest first. -/
theorem compared (bytes : Slice Std.U8) (a b : Entry) (ha : Valid bytes.val a) (hb : Valid bytes.val b)
    (na : Name (text bytes.val a)) (nb : Name (text bytes.val b)) :
    bald_coff_tail_merge.compare bytes a b = ok (lex (text bytes.val b).reverse (text bytes.val a).reverse) := by
  obtain ⟨u,isu,revu⟩ := ha.2
  obtain ⟨v,isv,revv⟩ := hb.2
  have front (e : Entry) (he : Valid bytes.val e) : ∃ (k : Std.Usize) (r : Slice Std.U8),
      UScalar.cast .Usize e.2.1 + core.num.Usize.saturating_sub (UScalar.cast .Usize e.2.2.1) 8#usize = ok k ∧
      Std.Usize.wrapping_add (UScalar.cast .Usize e.2.1) (core.num.Usize.saturating_sub (UScalar.cast .Usize e.2.2.1) 8#usize) = k ∧
      core.slice.index.SliceIndexRangeUsizeSlice.index {start := UScalar.cast .Usize e.2.1, «end» := k} bytes = ok r ∧
      r.val.reverse = (text bytes.val e).reverse.drop 8 := by
    have cap : bytes.val.length ≤ Std.Usize.max := bytes.property
    have inside := he.1
    obtain ⟨k,add,wadd,isk⟩ := Straight.plusSize (UScalar.cast .Usize e.2.1)
      (core.num.Usize.saturating_sub (UScalar.cast .Usize e.2.2.1) 8#usize) (by rw [saturate,enlarge,enlarge]; omega)
    rw [saturate,enlarge,enlarge] at isk
    have isk : k.val = e.2.1.val + (e.2.2.1.val - 8) := isk
    obtain ⟨r,run,isr⟩ := Stub.middle bytes (UScalar.cast .Usize e.2.1) k (by rw [enlarge]; omega) (by omega)
    refine ⟨k,r,add,wadd,run,?_⟩
    rw [isr,enlarge,isk,text,List.drop_reverse,List.take_take,List.length_take,List.length_drop]
    congr 2; omega
  obtain ⟨k,r,add,wadd,run,isr⟩ := front a ha
  obtain ⟨l,q,add',wadd',run',isq⟩ := front b hb
  have rest : compare.closure.Insts.CoreOpsFunctionFnOnceTupleOrdering.call_once (bytes,a,b) () =
      ok (lex q.val.reverse r.val.reverse) := by
    have sub (e : Entry) (r : Slice Std.U8) (h : r.val.reverse = (text bytes.val e).reverse.drop 8)
        (n : Name (text bytes.val e)) : Name r.val := by
      intro x m
      have := List.mem_reverse.mpr m
      rw [h] at this
      exact n x (List.mem_reverse.mp (List.mem_of_mem_drop this))
    simp only [compare.closure.Insts.CoreOpsFunctionFnOnceTupleOrdering.call_once,uncurry,lift,bind_ok,add,wadd,add',wadd']
    refine (Straight.pass run _).trans ?_
    refine (Straight.pass run' _).trans ?_
    exact reversed q r (sub b q isq nb) (sub a r isr na)
  simp only [bald_coff_tail_merge.compare,uncurry,lift,bind_ok]
  rw [isu,isv,words,revu,revv,← split 8 _ _ nb.reverse na.reverse,← isr,← isq]
  cases lex (pad 8 (text bytes.val b).reverse) (pad 8 (text bytes.val a).reverse) with
  | lt => rfl
  | gt => rfl
  | eq => exact rest

#print axioms reversed
#print axioms keyed
#print axioms compared

end TailOrder
