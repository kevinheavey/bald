import ResourceFill
import PeLinkMeaning

/-! Bald joins two blocks of a string table string by string, and refuses two different strings with one number. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_resource_values
open ResourceStore ResourceSteps ResourceDirs
open PeLink.Meaning (Link)
namespace ResourceStrings
set_option linter.unusedSimpArgs false

def bytes (xs : List Std.U8) : List UInt8 := xs.map fun b => b.val.toUInt8

/-- From `a` to `a'` the list has a string, which is `c` after its length. -/
structure Part (l : List Std.U8) (a a' : Nat) (p c : List Std.U8) : Prop where
  is : ∃ x y, p = x :: y :: c ∧ c.length = 2*(x.val+256*y.val)
  rest : l.drop a = p ++ l.drop a'

theorem Part.strings {l : List Std.U8} {a a' : Nat} {p c : List Std.U8} (h : Part l a a' p c) (d : List Std.U8) (n : Nat) :
    Link.strings (n+1) (bytes (p ++ d)) = (Link.strings n (bytes d)).map (bytes c :: ·) := by
  obtain ⟨x,y,rfl,len⟩ := h.is
  have ex : (x.val.toUInt8).toNat = x.val := by have := x.hmax; simp [Nat.toUInt8]
  have ey : (y.val.toUInt8).toNat = y.val := by have := y.hmax; simp [Nat.toUInt8]
  simp only [bytes,List.cons_append,List.map_cons,List.map_append,Link.strings]
  rw [ex,ey]; rw [ite_eq_right (by simp only [List.length_append,List.length_map]; omega)]
  rw [List.take_append_of_le_length (by simp; omega),List.drop_append_of_le_length (by simp; omega),List.take_of_length_le (by simp; omega),
    List.drop_of_length_le (by simp; omega)]
  rw [List.nil_append]
  cases Link.strings n (List.map (fun b => b.val.toUInt8) d) <;> rfl

private theorem cut (s : Slice Std.U8) (i n : Std.Usize) {v : Slice Std.U8} (h : bald_binary_read.slice s i n = ok (some v)) :
    i.val+n.val ≤ s.val.length ∧ v.val = Stub.field s.val i.val n.val := by
  have add := Std.Usize.checked_add_bv_spec i n
  cases sum : Std.Usize.checked_add i n with
  | none => simp [bald_binary_read.slice,bald_binary_read.range_end,lift,sum,core.option.Option.filter,core.option.Try.branch,core.option.FromResidual.from_residual] at h
  | some j =>
    rw [sum] at add
    have eq : j.val = i.val + n.val := add.2.1
    by_cases fit : i.val+n.val ≤ s.val.length
    · refine ⟨fit,?_⟩
      simp [bald_binary_read.slice,bald_binary_read.range_end,lift,sum,core.option.Option.filter,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
        core.option.Try.branch,eq,fit,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at h
      rw [← h]
      simp [List.slice,Stub.field]
    · simp [bald_binary_read.slice,bald_binary_read.range_end,lift,sum,core.option.Option.filter,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
        core.option.Try.branch,eq,fit,core.option.FromResidual.from_residual] at h

private theorem read16 {s : Slice Std.U8} {i : Std.Usize} {v : Std.U16} (h : bald_binary_read.read_u16_le s i = ok (some v)) :
    ∃ x y r, s.val.drop i.val = x :: y :: r ∧ v.val = x.val+256*y.val := by
  unfold bald_binary_read.read_u16_le at h
  obtain ⟨o,ho,h⟩ := got h
  cases o with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual] at h
  | some x =>
    obtain ⟨fit,val⟩ := cut s i 2#usize ho
    have len : x.length = (2#usize : Std.Usize).val := by rw [Slice.length,val]; simp [Stub.field]; simp at fit; omega
    simp only [bind_ok,core.option.Try.branch,core.array.TryFromArrayCopySlice.try_from,len,↓reduceDIte,core.result.Result.ok,lift] at h
    simp at h
    have fit : i.val+2 ≤ s.val.length := by simpa using fit
    refine ⟨s.val[i.val],s.val[i.val+1],s.val.drop (i.val+2),?_,?_⟩
    · rw [List.drop_eq_getElem_cons (by omega),List.drop_eq_getElem_cons (by omega)]
    · rw [← h,Stub.word16,Array.from_val,val,Stub.field,show ((2#usize : Std.Usize).val) = 2 from rfl,
        List.drop_eq_getElem_cons (by omega),List.drop_eq_getElem_cons (by omega)]
      simp only [List.take_succ_cons,List.take_zero,Stub.unsigned,Nat.mul_zero,Nat.add_zero]

/-- One string, as the loop reads it. -/
private theorem part {l f : Slice Std.U8} {a a' i1 : Std.Usize} {v : Std.U16} (h1 : bald_binary_read.read_u16_le l a = ok (some v))
    (i1v : i1.val = 2+2*v.val) (h4 : Usize.checked_add a i1 = some a')
    (h5 : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) l ⟨a,a'⟩ = ok (some f)) :
    ∃ c, Part l.val a.val a'.val f.val c ∧ c.length = 2*v.val := by
  obtain ⟨x,y,r,drop,vv⟩ := read16 h1
  have sum := Std.Usize.checked_add_bv_spec a i1
  rw [h4] at sum
  have eq : a'.val = a.val+(2+2*v.val) := by have := sum.2.1; omega
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get] at h5
  split at h5
  next fit =>
    simp only [ok.injEq,Option.some.injEq] at h5
    have fit : a'.val ≤ l.val.length := by simpa [Slice.length] using fit.2
    have fv : f.val = (l.val.drop a.val).take (2+2*v.val) := by
      rw [← h5,Slice.from_val,List.slice,eq]
      congr 1; omega
    have rlen : r.length+2 = l.val.length-a.val := by have := congrArg List.length drop; simp at this; omega
    refine ⟨r.take (2*v.val),⟨⟨x,y,?_,?_⟩,?_⟩,?_⟩
    · rw [fv,drop,show 2+2*v.val = (2*v.val+1)+1 by omega,List.take_succ_cons,List.take_succ_cons]
    · rw [List.length_take,← vv]; omega
    · rw [fv,eq,← List.drop_drop,List.take_append_drop]
    · rw [List.length_take]; omega
  next => simp at h5

/-- What a round of the loop does, unless it refuses. -/
private theorem round {left right : Slice Std.U8} {iter iter1 : core.ops.range.Range Std.I32} {k : Std.I32} {a b : Std.Usize} {m : alloc.vec.Vec Std.U8}
    (next : core.iter.range.IteratorRange.next core.iter.range.StepI32 iter = ok (some k,iter1)) {c}
    (h : strings.merge_strings_loop.body left right iter a b m = ok c) : c = done none ∨ ∃ a' b' m' p q x y, c = cont (iter1,a',b',m') ∧
      Part left.val a.val a'.val p x ∧ Part right.val b.val b'.val q y ∧ (x ≠ [] → y ≠ [] → x = y) ∧ m'.val = m.val ++ (if x = [] then q else p) := by
  unfold strings.merge_strings_loop.body at h
  simp only [next,bind_ok,uncurry_apply_pair] at h
  obtain ⟨o1,h1,h⟩ := got h
  cases o1 with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual] at h; exact .inl h.symm
  | some u =>
  simp only [core.option.Try.branch,bind_ok] at h
  obtain ⟨x0,hx0,h⟩ := got h
  simp only [lift,ok.injEq] at hx0
  subst x0
  obtain ⟨o2,h2,h⟩ := got h
  cases o2 with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual] at h; exact .inl h.symm
  | some v =>
  simp only [core.option.Try.branch,bind_ok] at h
  obtain ⟨y0,hy0,h⟩ := got h
  simp only [lift,ok.injEq] at hy0
  subst y0
  -- The sizes of both strings with their lengths, in either mode of arithmetic.
  have size : ∀ w : Std.U16, ∃ j j1, core.convert.num.FromUsizeU16.from w * 2#usize = ok j ∧ Std.Usize.wrapping_mul (core.convert.num.FromUsizeU16.from w) 2#usize = j ∧
      2#usize + j = ok j1 ∧ Std.Usize.wrapping_add 2#usize j = j1 ∧ j1.val = 2+2*w.val := by
    intro w
    have wide : (core.convert.num.FromUsizeU16.from w).val = w.val := by simp
    have small : w.val < 65536 := by have := w.hmax; simpa using this
    obtain ⟨j,mul,wmul,is⟩ := Straight.timesSize (core.convert.num.FromUsizeU16.from w) 2#usize (by scalar_tac)
    obtain ⟨j1,add,wadd,is1⟩ := Straight.plusSize 2#usize j (by scalar_tac)
    exact ⟨j,j1,mul,wmul,add,wadd,by simp at is is1; omega⟩
  obtain ⟨i,hi,h⟩ := got h
  obtain ⟨i1,hi1,h⟩ := got h
  have iv : i1.val = 2+2*u.val := by
    obtain ⟨j,j1,mul,wmul,add,wadd,is⟩ := size u
    simp only [mul,wmul,lift,ok.injEq] at hi
    subst hi
    simp only [add,wadd,lift,ok.injEq] at hi1
    subst hi1
    exact is
  obtain ⟨oa,ha,h⟩ := got h
  simp only [lift,ok.injEq] at ha
  cases oa with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual] at h; exact .inl h.symm
  | some a' =>
  simp only [core.option.Try.branch,bind_ok] at h
  obtain ⟨i2,hi2,h⟩ := got h
  obtain ⟨i3,hi3,h⟩ := got h
  have jv : i3.val = 2+2*v.val := by
    obtain ⟨j,j1,mul,wmul,add,wadd,is⟩ := size v
    simp only [mul,wmul,lift,ok.injEq] at hi2
    subst hi2
    simp only [add,wadd,lift,ok.injEq] at hi3
    subst hi3
    exact is
  obtain ⟨ob,hb,h⟩ := got h
  simp only [lift,ok.injEq] at hb
  cases ob with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual] at h; exact .inl h.symm
  | some b' =>
  simp only [core.option.Try.branch,bind_ok] at h
  obtain ⟨o5,h5,h⟩ := got h
  cases o5 with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual] at h; exact .inl h.symm
  | some f =>
  simp only [core.option.Try.branch,bind_ok,lift] at h
  obtain ⟨o6,h6,h⟩ := got h
  cases o6 with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual] at h; exact .inl h.symm
  | some g =>
  simp only [core.option.Try.branch,bind_ok,lift] at h
  obtain ⟨x,px,lx⟩ := part h1 iv ha h5
  obtain ⟨y,py,ly⟩ := part h2 jv hb h6
  have zx : core.convert.num.FromUsizeU16.from u ≠ 0#usize ↔ x ≠ [] := by
    rw [← List.length_pos_iff,lx]
    have : (core.convert.num.FromUsizeU16.from u).val = u.val := by simp
    constructor
    · intro n; have : (core.convert.num.FromUsizeU16.from u).val ≠ 0 := fun e => n (by scalar_tac)
      omega
    · intro n e; rw [e] at this; simp at this; omega
  have zy : core.convert.num.FromUsizeU16.from v ≠ 0#usize ↔ y ≠ [] := by
    rw [← List.length_pos_iff,ly]
    have : (core.convert.num.FromUsizeU16.from v).val = v.val := by simp
    constructor
    · intro n; have : (core.convert.num.FromUsizeU16.from v).val ≠ 0 := fun e => n (by scalar_tac)
      omega
    · intro n e; rw [e] at this; simp at this; omega
  refine (Classical.em (c = done none)).imp id fun not_ => ⟨a',b',?_⟩
  by_cases hx : x = []
  · have tx : ¬ (core.convert.num.FromUsizeU16.from u ≠ 0#usize) := fun n => zx.mp n hx
    simp only [bne_iff_ne,ne_eq,tx,ite_false,bind_ok] at h
    simp only [ne_eq] at tx
    obtain ⟨m',ext,h⟩ := got h
    simp only [ok.injEq] at h
    exact ⟨m',_,_,x,y,h.symm,px,py,fun n => absurd hx n,by rw [ite_eq_left hx]; exact ResourceFill.extended ext⟩
  · have tx : core.convert.num.FromUsizeU16.from u ≠ 0#usize := zx.mpr hx
    simp only [bne_iff_ne,ne_eq,tx,not_false_eq_true,ite_true,bind_ok] at h
    have fin : (∃ m', alloc.vec.Vec.extend_from_slice core.clone.CloneU8 m f = ok m' ∧ cont (iter1,a',b',m') = c) → (y ≠ [] → x = y) → ∃ m' p q x y, c = cont (iter1,a',b',m') ∧
        Part left.val a.val a'.val p x ∧ Part right.val b.val b'.val q y ∧ (x ≠ [] → y ≠ [] → x = y) ∧ m'.val = m.val ++ (if x = [] then q else p) :=
      fun ⟨m',ext,is⟩ same => ⟨m',_,_,x,y,is.symm,px,py,fun _ => same,by rw [ite_eq_right hx]; exact ResourceFill.extended ext⟩
    by_cases hy : y = []
    · have ty : ¬ (core.convert.num.FromUsizeU16.from v ≠ 0#usize) := fun n => zy.mp n hy
      simp only [ne_eq] at ty
      simp only [ty,ite_false] at h
      obtain ⟨m',ext,h⟩ := got h
      simp only [ok.injEq] at h
      exact fin ⟨m',ext,h⟩ fun n => absurd hy n
    · have ty : core.convert.num.FromUsizeU16.from v ≠ 0#usize := zy.mpr hy
      simp only [ty,not_false_eq_true,ite_true] at h
      obtain ⟨r,cmp,h⟩ := got h
      cases r with
      | true => simp at h; exact absurd h.symm not_
      | false =>
        simp only [Bool.false_eq_true,ite_false] at h
        obtain ⟨m',ext,h⟩ := got h
        simp only [ok.injEq] at h
        refine fin ⟨m',ext,h⟩ fun _ => ?_
        have same : f.val = g.val := by
          simp only [core.cmp.impls.PartialEqShared.ne,Slice.Insts.CoreCmpPartialEqSlice,core.cmp.PartialEq.ne.default,core.slice.cmp.PartialEqSlice.eq_u8,bind_ok,lift] at cmp
          have eq : f.val.map UScalar.val = g.val.map UScalar.val := by simpa using cmp
          exact List.map_injective_iff.mpr (fun _ _ e => by scalar_tac) eq
        obtain ⟨_,_,e1,_⟩ := px.is
        obtain ⟨_,_,e2,_⟩ := py.is
        rw [e1,e2] at same
        exact (List.cons.inj (List.cons.inj same).2).2

private theorem i32_val (k : Nat) (h : k ≤ 16) : (⟨BitVec.ofNat 32 k⟩ : Std.I32).val = k := by
  change (BitVec.ofNat 32 k).toInt = k
  rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_ofNat] <;> omega

private theorem next_i32 (k : Nat) (h : k < 16) : core.iter.range.IteratorRange.next core.iter.range.StepI32 ⟨⟨BitVec.ofNat 32 k⟩,16#i32⟩ =
    ok (some ⟨BitVec.ofNat 32 k⟩,⟨⟨BitVec.ofNat 32 (k+1)⟩,16#i32⟩) := by
  have v := i32_val k (by omega)
  have lt : core.iter.range.StepI32.partialOrdInst.lt ⟨BitVec.ofNat 32 k⟩ 16#i32 = ok true := by
    change ok (decide _) = _; rw [v]; simp; omega
  have copy : core.iter.range.StepI32.cloneInst.clone ⟨BitVec.ofNat 32 k⟩ = ok ⟨BitVec.ofNat 32 k⟩ := rfl
  have next : core.iter.range.StepI32.forward_checked (⟨BitVec.ofNat 32 k⟩ : Std.I32) 1#usize = ok (some ⟨BitVec.ofNat 32 (k+1)⟩) := by
    have max : IScalar.max .I32 = 2^31-1 := by simp [IScalar.max_def]
    change core.iter.range.IScalarStep.forward_checked _ _ = _
    unfold core.iter.range.IScalarStep.forward_checked
    rw [dite_eq_left (by rw [v,max]; simp; omega)]
    congr 2
    apply IScalar.eq_of_val_eq
    refine (Std.I32.ofInt_val_eq _).trans ?_
    refine Eq.trans ?_ (i32_val _ (by omega)).symm
    rw [v,show (1#usize : Std.Usize).val = 1 from rfl]
    simp
  simp only [core.iter.range.IteratorRange.next,lt,copy,bind_ok,ite_true]
  exact Straight.pass next _

private theorem last_i32 : core.iter.range.IteratorRange.next core.iter.range.StepI32 ⟨⟨BitVec.ofNat 32 16⟩,16#i32⟩ = ok (none,⟨⟨BitVec.ofNat 32 16⟩,16#i32⟩) := by
  have lt : core.iter.range.StepI32.partialOrdInst.lt ⟨BitVec.ofNat 32 16⟩ 16#i32 = ok false := by
    change ok (decide _) = _; rw [i32_val 16 (by omega)]; simp
  simp only [core.iter.range.IteratorRange.next,lt,bind_ok,Bool.false_eq_true,ite_false]

/-- The strings of two blocks, and those of the block that has all. -/
structure Joins (xs ys zs : List (List UInt8)) : Prop where
  same : ∀ i, xs.getD i [] ≠ [] → ys.getD i [] ≠ [] → xs.getD i [] = ys.getD i []
  has : ∀ i, zs.getD i [] = if xs.getD i [] = [] then ys.getD i [] else xs.getD i []

private theorem join_loop (left right : Slice Std.U8) (n : Nat) : ∀ (k : Nat) (a b : Std.Usize) (m r : alloc.vec.Vec Std.U8), k+n = 16 →
    strings.merge_strings_loop ⟨⟨BitVec.ofNat 32 k⟩,16#i32⟩ left right a b m = ok (some r) →
    ∃ d xs ys zs, r.val = m.val ++ d ∧ Link.strings n (bytes (left.val.drop a.val)) = some xs ∧ Link.strings n (bytes (right.val.drop b.val)) = some ys ∧
      Link.strings n (bytes d) = some zs ∧ Joins xs ys zs := by
  induction n with
  | zero =>
    intro k a b m r eq h
    obtain rfl : k = 16 := by omega
    unfold strings.merge_strings_loop at h
    obtain ⟨c,run,h⟩ := step h
    unfold strings.merge_strings_loop.body at run
    simp only [last_i32,bind_ok,uncurry_apply_pair] at run
    by_cases ea : a = left.len
    · by_cases eb : b = right.len
      · simp [ea,eb,core.bool.Bool.then_some] at run
        subst run
        simp at h
        refine ⟨[],[],[],[],by rw [h]; simp,?_,?_,rfl,⟨by simp,by simp⟩⟩
        · rw [ea,List.drop_eq_nil_of_le (by simp [Slice.length])]; rfl
        · rw [eb,List.drop_eq_nil_of_le (by simp [Slice.length])]; rfl
      · simp [ea,eb,core.bool.Bool.then_some] at run; subst run; simp at h
    · simp [ea,core.bool.Bool.then_some] at run; subst run; simp at h
  | succ n ih =>
    intro k a b m r eq h
    unfold strings.merge_strings_loop at h
    obtain ⟨c,run,h⟩ := step h
    rcases round (next_i32 k (by omega)) run with rfl | ⟨a',b',m',p,q,x,y,rfl,px,py,same,mv⟩
    · simp at h
    · obtain ⟨d,xs,ys,zs,rv,sx,sy,sz,j⟩ := ih (k+1) a' b' m' r (by omega) h
      have empty : ∀ s : List Std.U8, bytes s = [] ↔ s = [] := fun s => by simp [bytes]
      refine ⟨(if x = [] then q else p) ++ d,bytes x :: xs,bytes y :: ys,bytes (if x = [] then y else x) :: zs,by rw [rv,mv,List.append_assoc],?_,?_,?_,?_,?_⟩
      · rw [px.rest,px.strings,sx]; rfl
      · rw [py.rest,py.strings,sy]; rfl
      · by_cases hx : x = []
        · rw [ite_eq_left hx,ite_eq_left hx,py.strings,sz]; rfl
        · rw [ite_eq_right hx,ite_eq_right hx,px.strings,sz]; rfl
      · intro i
        cases i with
        | zero =>
          simp only [List.getD_cons_zero,ne_eq,empty]
          exact fun u v => by rw [same u v]
        | succ i => simpa only [List.getD_cons_succ] using j.same i
      · intro i
        cases i with
        | zero => simp only [List.getD_cons_zero,empty]; split <;> rfl
        | succ i => simpa only [List.getD_cons_succ] using j.has i

/-- **Joining two blocks** gives one with the strings of both, each in its place. Where both have a string, it is the same one. -/
theorem merge_joins {left right : Slice Std.U8} {r : alloc.vec.Vec Std.U8} (h : strings.merge_strings left right = ok (some r)) :
    ∃ xs ys zs, Link.strings 16 (bytes left.val) = some xs ∧ Link.strings 16 (bytes right.val) = some ys ∧ Link.strings 16 (bytes r.val) = some zs ∧ Joins xs ys zs := by
  unfold strings.merge_strings at h
  simp only [lift,bind_ok] at h
  obtain ⟨d,xs,ys,zs,rv,sx,sy,sz,j⟩ := join_loop left right 16 0 0#usize 0#usize _ r rfl h
  refine ⟨xs,ys,zs,by simpa using sx,by simpa using sy,?_,j⟩
  rw [rv]
  simpa [alloc.vec.Vec.with_capacity] using sz

#print axioms merge_joins
end ResourceStrings
