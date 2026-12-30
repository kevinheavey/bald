import CoffOpen
import MarkHot

/-! Bald finds the long name of a section by counting those before it. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index.long_names
namespace CoffLong
set_option linter.unusedSimpArgs false

/-- The number of sections before `n` with a long name. -/
def before (g : Nat → Option SectionName) (n : Nat) : Nat := ((List.range n).filter fun i => (g i).isSome).length

theorem before_le (g : Nat → Option SectionName) (n : Nat) : before g n ≤ n := by
  simpa [before] using List.length_filter_le (fun i => (g i).isSome) (List.range n)

theorem before_succ (g : Nat → Option SectionName) (n : Nat) : before g (n+1) = before g n + if (g n).isSome then 1 else 0 := by
  simp only [before,List.range_succ,List.filter_append,List.length_append]
  cases h : (g n).isSome <;> simp [h]

theorem before_add (g : Nat → Option SectionName) (a b : Nat) :
    before g (a+b) = before g a + ((List.range b).filter fun j => (g (a+j)).isSome).length := by
  simp only [before,List.range_add,List.filter_append,List.length_append,List.filter_map,List.length_map]
  rfl

/-- What the table has after the names of the sections below `n`. -/
structure Base (l : LongNames) (n : Nat) (g : Nat → Option SectionName) : Prop where
  later : ∀ i, n ≤ i → g i = none
  small : n < 2^32
  /-- Each block has a bit for each of its sections, and the number before it. -/
  blocks : ∀ b (h : b < l.blocks.val.length), (∀ k < 64, l.blocks.val[b].1.val.testBit k = (g (64*b+k)).isSome) ∧ l.blocks.val[b].2.val = before g (64*b)
  covered : ∀ i, (g i).isSome → i/64 < l.blocks.val.length
  count : l.names.val.length = before g n
  names : ∀ i x, g i = some x → l.names.val[before g i]? = some x

/-- There is no block that no section needs. -/
structure Kept (l : LongNames) (n : Nat) (g : Nat → Option SectionName) : Prop extends Base l n g where
  few : l.blocks.val.length ≤ (n+63)/64

theorem count_low (w low : Std.U64) (m : Nat) (lt : m < 64) (is : low.val = 2^m-1) :
    (core.num.U64.count_ones (w &&& low)).val = ((List.range m).filter fun j => w.val.testBit j).length := by
  change ((w.bv &&& low.bv).cpop.setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (BitVec.toNat_cpop_le _) (by decide)),Wasm.Marks.ones,Wasm.Marks.hot]
  have whole : List.range 64 = List.range m ++ (List.range (64-m)).map (m+·) := by rw [← List.range_add]; congr 1; omega
  have bit (j : Nat) : (w.bv &&& low.bv).getLsbD j = (w.val.testBit j && decide (j < m)) := by
    rw [BitVec.getLsbD_and]
    congr 1
    change low.val.testBit j = _
    rw [is,Nat.testBit_two_pow_sub_one]
  rw [whole,List.filter_append,List.length_append]
  have none_ : ((List.range (64-m)).map (m+·)).filter (w.bv &&& low.bv).getLsbD = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    rw [bit]; simp
  rw [none_,List.length_nil,Nat.add_zero]
  congr 1
  apply List.filter_congr
  intro j hj
  rw [bit]; simp [List.mem_range.mp hj]

private theorem shl_one (m : Std.Usize) (lt : m.val < 64) : ∃ b : Std.U64, (1#u64 : Std.U64) <<< m = ok b ∧
    Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 m) = b ∧ b.val = 2^m.val := by
  refine ⟨⟨(1#u64 : Std.U64).bv <<< m.val⟩,?_,?_,?_⟩
  · change UScalar.shiftLeft (1#u64 : Std.U64) m.val = _
    simp only [UScalar.shiftLeft,show m.val < UScalarTy.U64.numBits from lt,ite_true]
    rfl
  · have cast : (UScalar.cast .U32 m : Std.U32).val = m.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (Nat.lt_trans lt (by decide))
    have := Straight.shlU64By 1#u64 (UScalar.cast .U32 m) (by rw [cast]; exact lt)
    rw [cast] at this; exact this
  · change ((1#64 : BitVec 64) <<< m.val).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    simp
    exact Nat.pow_lt_pow_right (by decide) lt

private theorem has_bit (w b : Std.U64) (m : Nat) (is : b.val = 2^m) : (w &&& b != 0#u64) = w.val.testBit m := by
  have v : (w &&& b).val = 2^m * (w.val.testBit m).toNat := by rw [UScalar.val_and,is,Nat.and_two_pow,Nat.mul_comm]
  rw [Bool.eq_iff_iff,bne_iff_ne]
  constructor
  · intro no
    by_contra z
    apply no
    apply UScalar.eq_of_val_eq
    rw [v]
    simp [Bool.eq_false_iff.mpr z]
  · intro t e
    have := congrArg UScalar.val e
    rw [v,t] at this
    simp at this

/-- Whether section `i` has a long name, and the number of those before it. -/
theorem rank_exact {l : LongNames} {n : Nat} {g : Nat → Option SectionName} (k : Base l n g) (i : Std.Usize) :
    ∃ r, LongNames.rank l i = ok r ∧ (l.blocks.val.length ≤ i.val/64 → r = none) ∧
      (i.val/64 < l.blocks.val.length → ∃ c : Std.Usize, r = some ((g i.val).isSome,c) ∧ c.val = before g i.val) := by
  obtain ⟨d,r1,v1⟩ := Straight.result (Std.Usize.div_spec i (y := 64#usize) (by simp))
  simp only [UScalar.ofNatCore_val_eq] at v1
  unfold LongNames.rank
  have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Std.U64 × Std.U32)) (alloc.vec.Vec.deref l.blocks) d = ok l.blocks.val[i.val/64]? := by
    simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,alloc.vec.Vec.deref,v1]
  simp only [r1,got,bind_ok,bind_tc_ok]
  by_cases lt : i.val/64 < l.blocks.val.length
  · obtain ⟨bits,first⟩ := k.blocks _ lt
    rw [List.getElem?_eq_getElem lt]
    generalize l.blocks.val[i.val/64] = p at bits first
    obtain ⟨w,c⟩ := p
    dsimp only at bits first
    obtain ⟨m,r2,v2⟩ := Straight.result (Std.Usize.rem_spec i (y := 64#usize) (by simp))
    simp only [UScalar.ofNatCore_val_eq] at v2
    have small' : m.val < 64 := by omega
    obtain ⟨b,r3,r4,v3⟩ := shl_one m small'
    have pos : 1 ≤ b.val := by rw [v3]; exact Nat.one_le_two_pow
    obtain ⟨low,s1,s2,lv⟩ : ∃ low : Std.U64, b - 1#u64 = ok low ∧ Std.U64.wrapping_sub b 1#u64 = low ∧ low.val = 2^m.val-1 := by
      obtain ⟨z,a,b',c'⟩ := Straight.minus64 b 1#u64 (by simpa using pos)
      exact ⟨z,a,b',by rw [c',v3]; rfl⟩
    have cnt := count_low w low m.val small' lv
    have wide (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
    have total : before g i.val = c.val + ((List.range m.val).filter fun j => w.val.testBit j).length := by
      rw [show i.val = 64*(i.val/64)+m.val by omega,before_add,first]
      congr 2
      apply List.filter_congr
      intro j hj
      have := List.mem_range.mp hj
      rw [bits j (by omega)]
    obtain ⟨sum,p1,p2,sv⟩ := Straight.plusSize (UScalar.cast .Usize c) (UScalar.cast .Usize (core.num.U64.count_ones (w &&& low))) (by
      rw [wide,wide,cnt,← total]; have := before_le g i.val; scalar_tac)
    refine ⟨some ((g i.val).isSome,sum),?_,fun le => absurd lt (by omega),fun _ => ⟨sum,rfl,by rw [sv,wide,wide,cnt,total]⟩⟩
    have here : (w &&& b != 0#u64) = (g i.val).isSome := by
      rw [has_bit w b m.val v3,bits m.val small']
      congr 2; omega
    simp only [core.option.Try.branch,r2,r3,r4,s1,s2,p1,p2,lift,bind_ok,bind_tc_ok]
    simp only [uncurry_apply_pair,r3,r4,s1,s2,p1,p2,here,bind_ok,bind_tc_ok]
  · rw [List.getElem?_eq_none (by omega)]
    refine ⟨none,by simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok],fun _ => rfl,fun h => absurd h lt⟩

theorem before_same {g : Nat → Option SectionName} {a : Nat} : ∀ {b : Nat}, a ≤ b → (∀ i, a ≤ i → i < b → g i = none) → before g b = before g a := by
  intro b
  induction b with
  | zero => intro le _; rw [Nat.le_zero.mp le]
  | succ b ih =>
    intro le none_
    by_cases e : a = b+1
    · rw [e]
    · rw [before_succ,none_ b (by omega) (by omega),ih (by omega) fun i lo hi => none_ i lo (by omega)]; rfl

theorem Kept.mono {l : LongNames} {n m : Nat} {g : Nat → Option SectionName} (k : Kept l n g) (le : n ≤ m) (small : m < 2^32) : Kept l m g :=
  { later := fun i h => k.later i (by omega), small, blocks := k.blocks, covered := k.covered, names := k.names
    count := by rw [k.count,before_same le fun i h _ => k.later i h]
    few := by have := k.few; omega }

theorem get_exact {l : LongNames} {n : Nat} {g : Nat → Option SectionName} (k : Kept l n g) (i : Std.Usize) :
    LongNames.get l i = ok (g i.val) := by
  obtain ⟨r,run,out,in_⟩ := rank_exact k.toBase i
  unfold LongNames.get
  by_cases lt : i.val/64 < l.blocks.val.length
  · obtain ⟨c,rfl,cv⟩ := in_ lt
    simp only [run,core.option.Try.branch,bind_ok,bind_tc_ok]
    cases h : g i.val with
    | none => simp
    | some x =>
      have at_ := k.names _ _ h
      rw [← cv] at at_
      have : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice SectionName) (alloc.vec.Vec.deref l.names) c = ok (some x) := by
        simp only [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice]
        change ok _ = _
        congr 1
        simpa [alloc.vec.Vec.deref] using at_
      simp [this,core.option.Option.copied]
  · have := out (by omega)
    subst this
    simp only [run,core.option.Try.branch,bind_ok,bind_tc_ok,core.option.FromResidual.from_residual]
    cases h : g i.val with
    | none => rfl
    | some x => exact absurd (k.covered i.val (by simp [h])) lt

/-- Nothing comes after the last block. -/
private theorem no_more (v : alloc.vec.Vec (Std.U64 × Std.U32)) (i : Std.Usize) (is : i.val = v.val.length) :
    ∃ s b1 it b2 back_, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice (Std.U64 × Std.U32)) v ⟨i⟩ = ok (s,b1) ∧
      MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter s = ok (it,b2) ∧ LongNames.set_loop it (fun im => im) = ok back_ ∧ b1 (b2 back_) = v := by
  have empty : (v.slice.drop i).val = [] := by
    have : (v.slice.drop i).val = v.val.drop i.val := by simp; rfl
    rw [this]; exact List.drop_eq_nil_of_le (by omega)
  have fits : i.val ≤ v.slice.length := show i.val ≤ v.val.length by omega
  have cut : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice (Std.U64 × Std.U32)) v ⟨i⟩ =
      ok (v.slice.drop i,fun s => ⟨.from (v.slice.val.setSlice! i.val s.val) (by simp)⟩) := by
    unfold alloc.vec.Vec.index_mut
    simp only [core.slice.index.SliceIndexRangeFromUsizeSlice,core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut]
    rw [ite_eq_left fits]
    simp only [bind_tc_ok]
    rfl
  refine ⟨v.slice.drop i,_,⟨v.slice.drop i,0⟩,_,⟨v.slice.drop i,0⟩,cut,rfl,?_,?_⟩
  · unfold LongNames.set_loop
    refine LoopRounds.last ?_
    have : core.slice.iter.IteratorIterMut.next (T := Std.U64 × Std.U32) ⟨v.slice.drop i,0⟩ = ok (none,⟨v.slice.drop i,0⟩,fun it _ => it) := by
      unfold core.slice.iter.IteratorIterMut.next
      rw [dite_eq_right]
      simp [empty]
    simp only [LongNames.set_loop.body,this,bind_ok,bind_tc_ok,uncurry_apply_pair]
  · apply alloc.vec.Vec.ext
    show (Slice.from (v.slice.val.setSlice! i.val (v.slice.drop i).val) _).val = v.slice.val
    rw [Slice.from_val,empty]
    simp [List.setSlice!]

theorem before_congr {f g : Nat → Option SectionName} {a : Nat} (same : ∀ i < a, f i = g i) : before f a = before g a := by
  unfold before
  rw [List.filter_congr fun i hi => by rw [same i (List.mem_range.mp hi)]]

/-- Parsing gives each section at most one long name, in the order of the sections. -/
theorem set_exact {l : LongNames} {n : Nat} {g : Nat → Option SectionName} (k : Kept l n g) (i : Std.Usize) (le : n ≤ i.val) (small : i.val+1 < 2^32)
    (x : SectionName) : ∃ m, LongNames.set l i x = ok m ∧ Kept m (i.val+1) fun j => if j = i.val then some x else g j := by
  have k := k.mono le (by omega)
  have room := before_le g i.val
  have count := k.count
  obtain ⟨d,r1,v1⟩ := Straight.result (Std.Usize.div_spec i (y := 64#usize) (by simp))
  obtain ⟨m,r2,v2⟩ := Straight.result (Std.Usize.rem_spec i (y := 64#usize) (by simp))
  simp only [UScalar.ofNatCore_val_eq] at v1 v2
  obtain ⟨e,p1,p2,ev⟩ := Straight.plusSize d 1#usize (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac)
  simp only [UScalar.ofNatCore_val_eq] at ev
  have fillv : (UScalar.cast .U32 (alloc.vec.Vec.len l.names) : Std.U32).val = before g i.val := by
    rw [UScalar.cast_val_eq,← count]
    simp only [alloc.vec.Vec.len_val]
    exact Nat.mod_eq_of_lt (by rw [show l.names.length = _ from count]; exact Nat.lt_of_le_of_lt room (Nat.lt_trans (Nat.lt_succ_self _) small))
  obtain ⟨v,made,vl,base⟩ : ∃ v, (if d ≥ alloc.vec.Vec.len l.blocks then
      alloc.vec.Vec.resize (core.clone.CloneTuple2 core.clone.CloneU64 core.clone.CloneU32) l.blocks e (0#u64,UScalar.cast .U32 (alloc.vec.Vec.len l.names))
      else ok l.blocks) = ok v ∧ v.val.length = d.val+1 ∧ Base ⟨v,l.names⟩ i.val g := by
    have few := k.few
    by_cases more : d ≥ alloc.vec.Vec.len l.blocks
    · rw [ite_eq_left more]
      have more : l.blocks.val.length ≤ d.val := by simpa [UScalar.le_equiv] using more
      obtain ⟨v,run,vv⟩ := Straight.result (alloc.vec.Vec.resize_spec (core.clone.CloneTuple2 core.clone.CloneU64 core.clone.CloneU32) l.blocks e
        (0#u64,UScalar.cast .U32 (alloc.vec.Vec.len l.names)) (by simp [core.clone.CloneTuple2,core.clone.CloneTuple2.clone,core.clone.CloneU64,core.clone.CloneU32]))
      have vv : v.val = l.blocks.val ++ List.replicate (e.val-l.blocks.val.length) (0#u64,UScalar.cast .U32 (alloc.vec.Vec.len l.names)) := by
        rw [vv,List.resize,ite_eq_left (Nat.zero_le _),List.take_of_length_le (by omega)]
      refine ⟨v,run,by rw [vv,List.length_append,List.length_replicate]; omega,{ later := k.later, small := k.small, count, names := k.names, covered := ?_, blocks := ?_ }⟩
      · intro b hb
        have hb : b < v.val.length := hb
        by_cases old : b < l.blocks.val.length
        · have : v.val[b] = l.blocks.val[b] := by simp only [vv]; exact List.getElem_append_left old
          show (∀ k < 64, v.val[b].1.val.testBit k = _) ∧ v.val[b].2.val = _
          rw [this]; exact k.blocks b old
        · have : v.val[b] = (0#u64,UScalar.cast .U32 (alloc.vec.Vec.len l.names)) := by
            simp only [vv]
            rw [List.getElem_append_right (by omega),List.getElem_replicate]
          have none_ : ∀ j, 64*b ≤ j → g j = none := by
            intro j hj
            cases h : g j with
            | none => rfl
            | some y => have := k.covered j (by simp [h]); omega
          show (∀ k < 64, v.val[b].1.val.testBit k = _) ∧ v.val[b].2.val = _
          rw [this]
          refine ⟨fun k _ => by rw [none_ _ (by omega)]; simp,?_⟩
          show (UScalar.cast .U32 (alloc.vec.Vec.len l.names) : Std.U32).val = _
          rw [fillv]
          have hb : b ≤ i.val/64 := by rw [vv,List.length_append,List.length_replicate] at hb; omega
          exact before_same (by omega) fun j lo _ => none_ j lo
      · intro j hj
        have := k.covered j hj
        show _ < v.val.length
        rw [vv,List.length_append]; omega
    · rw [ite_eq_right more]
      have more : d.val < l.blocks.val.length := by
        have := more; simp only [ge_iff_le,UScalar.le_equiv] at this; simpa using this
      exact ⟨_,rfl,by omega,k.toBase⟩
  have none_ : g i.val = none := k.later _ (Nat.le_refl _)
  obtain ⟨r,ranked,_,in_⟩ := rank_exact base i
  obtain ⟨c,rfl,cv⟩ := in_ (by show _ < v.val.length; omega)
  rw [none_] at ranked
  have last : c = alloc.vec.Vec.len l.names := UScalar.eq_of_val_eq (by rw [cv]; simp [count])
  obtain ⟨names,push,nv⟩ := Straight.result (alloc.vec.Vec.push_spec l.names x (by scalar_tac))
  obtain ⟨b,r3,r4,bv⟩ := shl_one m (by omega)
  have dl : d.val < v.val.length := by omega
  obtain ⟨⟨old,back_⟩,found,oldv,same⟩ : ∃ r : (Std.U64 × Std.U32) × (Std.U64 × Std.U32 → alloc.vec.Vec (Std.U64 × Std.U32)),
      alloc.vec.Vec.index_mut_usize v d = ok r ∧ r.1 = v.val[d.val] ∧ r.2 = v.set d := by
    obtain ⟨r,run,is⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v d dl)
    exact ⟨r,run,is⟩
  dsimp only at same oldv
  subst same
  let entry : Std.U64 × Std.U32 := (old.1 ||| b,old.2)
  have wv : (v.set d entry).val = v.val.set d.val entry := by simp
  obtain ⟨s,b1,it,b2,z,f1,f2,f3,f4⟩ := no_more (v.set d entry) e (by rw [wv,List.length_set]; omega)
  refine ⟨⟨v.set d entry,names⟩,?_,?_⟩
  · unfold LongNames.set
    simp only [r1,p1,p2,lift,made,ranked,core.option.Option.expect,ofOption,Option.isSome,Bool.false_eq_true,ite_false,last,ite_true,push,r2,r3,r4,
      alloc.vec.Vec.index_mut_slice_index,found,bind_ok,bind_tc_ok,uncurry_apply_pair]
    obtain ⟨o1,o2⟩ := old
    dsimp only [entry] at f1 f4 ⊢
    simp only [f1,f2,f3,f4,bind_ok,bind_tc_ok,uncurry_apply_pair]
  · have apart : ∀ j < i.val, (if j = i.val then some x else g j) = g j := fun j lt => ite_eq_right (by omega)
    have own := base.blocks d.val dl
    have own : (∀ k < 64, old.1.val.testBit k = (g (64*d.val+k)).isSome) ∧ old.2.val = before g (64*d.val) := by rw [oldv]; exact own
    refine { later := fun j h => ?_, small, blocks := fun b' hb => ?_, covered := fun j hj => ?_, count := ?_, names := fun j y hj => ?_, few := ?_ }
    · rw [ite_eq_right (by omega)]; exact k.later j (by omega)
    · have hb : b' < (v.set d entry).val.length := hb
      have len : b' < v.val.length := by rw [wv,List.length_set] at hb; exact hb
      show (∀ k < 64, (v.set d entry).val[b'].1.val.testBit k = _) ∧ (v.set d entry).val[b'].2.val = _
      have lower := before_congr fun j (h : j < 64*b') => apart j (by omega)
      by_cases here : b' = d.val
      · have at_ : (v.set d entry).val[b'] = entry := by simp only [wv,here]; exact List.getElem_set_self ..
        rw [at_,lower,here]
        refine ⟨fun k hk => ?_,own.2⟩
        have : entry.1.val.testBit k = (old.1.val.testBit k || decide (m.val = k)) := by
          show (old.1 ||| b).val.testBit k = _
          rw [UScalar.val_or,Nat.testBit_or,bv,Nat.testBit_two_pow]
        rw [this,own.1 k hk]
        by_cases e : m.val = k
        · rw [ite_eq_left (by omega)]; simp [e]
        · rw [ite_eq_right (by omega)]; simp [e]
      · have at_ : (v.set d entry).val[b'] = v.val[b'] := by simp only [wv]; exact List.getElem_set_ne (fun e => here e.symm) _
        rw [at_,lower]
        refine ⟨fun k hk => ?_,(base.blocks b' len).2⟩
        rw [ite_eq_right (by omega)]
        exact (base.blocks b' len).1 k hk
    · show _ < (v.set d entry).val.length
      rw [wv,List.length_set]
      by_cases e : j = i.val
      · omega
      · rw [ite_eq_right e] at hj; exact base.covered j hj
    · show names.val.length = _
      rw [nv,List.length_append,List.length_singleton,before_succ,before_congr apart,count]
      simp
    · show names.val[_]? = _
      by_cases e : j = i.val
      · rw [ite_eq_left e] at hj
        rw [e,before_congr apart,nv,← count,List.getElem?_append_right (Nat.le_refl _)]
        simpa using hj
      · rw [ite_eq_right e] at hj
        have lt : j < i.val := by
          by_contra no
          rw [k.later j (by omega)] at hj; cases hj
        have at_ := k.names j y hj
        rw [before_congr fun q h => apart q (by omega),nv,List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]
        exact at_
    · show (v.set d entry).val.length ≤ _
      rw [wv,List.length_set]; omega

#print axioms get_exact
#print axioms set_exact
#print axioms rank_exact
end CoffLong
