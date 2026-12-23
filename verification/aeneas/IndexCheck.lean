import CodeviewReindex
import Straight

/-! An incremental PDB keeps old type indices only if no two old types share one. The check marks each index in a bitmap whose storage is
reused, so old bits must not matter. -/
open Aeneas Aeneas.Std Result ControlFlow bald_codeview_reindex
namespace IndexCheck
set_option linter.unusedSimpArgs false

/-- The first index of a type that is not built in. -/
def first : Nat := 4096

/-- Every index is one of `count`, and none occurs twice. -/
def Sound (mapping : List Std.U32) (count : Nat) : Prop :=
  (∀ v ∈ mapping, first ≤ v.val ∧ v.val < first + count) ∧ mapping.Nodup

/-- Whether bit `n` of the bitmap is set. -/
def bit (s : List Std.U32) (n : Nat) : Bool := (s.getD (n/32) 0#u32).val.testBit (n%32)

private theorem firstv : bald_codeview_types.FIRST.val = first := by simp [bald_codeview_types.FIRST,first]

private theorem one_bit (i : Std.Usize) (lt : i.val < 32) :
    ∃ b : Std.U32, 1#u32 <<< i = ok b ∧ Std.U32.wrapping_shl 1#u32 (UScalar.cast .U32 i) = b ∧ b.val = 2^i.val := by
  have v : (1#32 <<< i.val).toNat = 2^i.val := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    have : 2^i.val < 2^32 := Nat.pow_lt_pow_right (by decide) lt
    simp; omega
  refine ⟨⟨1#32 <<< i.val⟩,?_,?_,v⟩
  · change UScalar.shiftLeft 1#u32 i.val = _
    unfold UScalar.shiftLeft
    rw [ite_eq_left (show i.val < UScalarTy.U32.numBits from lt)]
    rfl
  · apply (UScalar.eq_equiv_bv_eq _ _).mpr
    have c : (UScalar.cast .U32 i).val = i.val := by simp; omega
    change (1#32) <<< ((UScalar.cast .U32 i).val % 32) = 1#32 <<< i.val
    rw [c,Nat.mod_eq_of_lt lt]

/-- Marking an index: refused if it is out of range or marked, and no other bit changes. -/
private theorem claim_run (s : Slice Std.U32) (count : Std.Usize) (v : Std.U32) (room : count.val ≤ 32 * s.val.length) :
    ∃ r out, claim s count v = ok (r,out) ∧
      if first ≤ v.val ∧ v.val < first + count.val ∧ bit s.val (v.val - first) = false then
        r = .Ok () ∧ out.val.length = s.val.length ∧ ∀ n, bit out.val n = (bit s.val n || decide (n = v.val - first))
      else ∃ e, r = .Err e := by
  have spec := U32.checked_sub_bv_spec v bald_codeview_types.FIRST
  unfold claim
  cases o : U32.checked_sub v bald_codeview_types.FIRST with
  | none =>
    rw [o] at spec
    refine ⟨_,s,by simp only [o,lift,bind_ok,bind_tc_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from]; rfl,?_⟩
    rw [ite_eq_right (by rw [firstv] at spec; omega)]
    exact ⟨_,rfl⟩
  | some x =>
    rw [o] at spec
    rw [firstv] at spec
    have xv : x.val = v.val - first := by omega
    have cv : (UScalar.cast .Usize x : Std.Usize).val = x.val := by simp
    by_cases far : count.val ≤ x.val
    · refine ⟨_,s,by
        simp only [o,lift,bind_ok,bind_tc_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
        rw [ite_eq_left (show UScalar.cast .Usize x ≥ count by change count.val ≤ (UScalar.cast .Usize x : Std.Usize).val; omega)],?_⟩
      rw [ite_eq_right (by omega)]
      exact ⟨_,rfl⟩
    · have wide : (32#usize : Std.Usize).val = 32 := rfl
      obtain ⟨i,ri,iv⟩ := Straight.result (UScalar.rem_spec (UScalar.cast .Usize x) (y := 32#usize) (by simp))
      obtain ⟨q,rq,qv⟩ := UScalar.div_spec (UScalar.cast .Usize x) (y := 32#usize) (by simp)
      rw [cv,wide] at iv qv
      have low : i.val < 32 := by omega
      obtain ⟨b,rb,wb,bv⟩ := one_bit i low
      have inside : q.val < s.val.length := by omega
      obtain ⟨⟨slot,back⟩,ix,sv,bk⟩ := Straight.result (Slice.index_mut_usize_spec s q inside)
      have old : s.val.getD q.val 0#u32 = slot := by rw [sv]; simp [List.getD,inside]
      have test : (slot &&& b != 0#u32) = bit s.val (v.val - first) := by
        have e : bit s.val (v.val - first) = slot.val.testBit i.val := by unfold bit; rw [← xv,← qv,← iv,old]
        have a : (slot &&& b).val = (slot.val.testBit i.val).toNat * 2^i.val := by rw [UScalar.val_and,bv,Nat.and_two_pow]
        rw [e]
        cases t : slot.val.testBit i.val with
        | true =>
          rw [t] at a
          have : (slot &&& b).val ≠ 0 := by rw [a]; have := Nat.two_pow_pos i.val; simp
          exact bne_iff_ne.mpr (fun z => this (by rw [z]; rfl))
        | false =>
          rw [t] at a
          have : slot &&& b = 0#u32 := UScalar.eq_of_val_eq (by rw [a]; simp)
          rw [this]; rfl
      cases marked : bit s.val (v.val - first) with
      | true =>
        rw [marked] at test
        refine ⟨_,_,by
          simp only [o,lift,bind_ok,bind_tc_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
          rw [ite_eq_right (show ¬ UScalar.cast .Usize x ≥ count by change ¬ count.val ≤ (UScalar.cast .Usize x : Std.Usize).val; omega)]
          simp only [ri,rb,wb,rq,ix,uncurry,bind_ok,bind_tc_ok,test,ite_true]; rfl,?_⟩
        rw [ite_eq_right (by simp)]
        exact ⟨_,rfl⟩
      | false =>
        rw [marked] at test
        refine ⟨.Ok (),back (slot ||| b),by
          simp only [o,lift,bind_ok,bind_tc_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
          rw [ite_eq_right (show ¬ UScalar.cast .Usize x ≥ count by change ¬ count.val ≤ (UScalar.cast .Usize x : Std.Usize).val; omega)]
          simp only [ri,rb,wb,rq,ix,uncurry,bind_ok,bind_tc_ok,test,Bool.false_eq_true,ite_false],?_⟩
        rw [ite_eq_left ⟨by omega,by omega,rfl⟩,bk]
        refine ⟨rfl,by simp,fun n => ?_⟩
        rw [← xv]
        unfold bit
        rw [Slice.set_val_eq]
        by_cases here : n / 32 = q.val
        · have a : (s.val.set q.val (slot ||| b)).getD (n/32) 0#u32 = slot ||| b := by rw [here]; simp [List.getD,inside]
          rw [a,here,old,UScalar.val_or,bv,Nat.testBit_or,Nat.testBit_two_pow]
          congr 1
          exact decide_eq_decide.mpr (by omega)
        · have a : (s.val.set q.val (slot ||| b)).getD (n/32) 0#u32 = s.val.getD (n/32) 0#u32 := by
            simp only [List.getD]; rw [List.getElem?_set_ne (Ne.symm here)]
          have other : ¬ n = x.val := fun e => here (by rw [e,qv])
          rw [a]
          simp [other]

private theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

/-- The rest of the indices, after `done` has been marked. -/
private theorem loop_run (mapping : Slice Std.U32) (count : Std.Usize) (n : Nat) : ∀ (i : Nat) (scratch : alloc.vec.Vec Std.U32), mapping.val.length - i = n →
    count.val ≤ 32 * scratch.val.length →
    ∃ r out, check_space_loop ⟨mapping,i⟩ count scratch = ok (r,out) ∧
      (r = .Ok () ↔ (∀ v ∈ mapping.val.drop i, first ≤ v.val ∧ v.val < first + count.val ∧ bit scratch.val (v.val - first) = false) ∧ (mapping.val.drop i).Nodup) := by
  induction n with
  | zero =>
    intro i scratch left _
    refine ⟨.Ok (),scratch,?_,by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
    unfold check_space_loop
    rw [loop.eq_def]
    simp [check_space_loop.body,core.slice.iter.IteratorSliceIter.next,show ¬ i < mapping.val.length by omega]
  | succ n ih =>
    intro i scratch left room
    have lt : i < mapping.val.length := by omega
    have next : core.slice.iter.IteratorSliceIter.next ⟨mapping,i⟩ = ok (some mapping.val[i],⟨mapping,i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]
      rfl
    rw [List.drop_eq_getElem_cons lt]
    obtain ⟨r,out,run,are⟩ := claim_run scratch.slice count mapping.val[i] room
    unfold check_space_loop
    rw [loop.eq_def]
    split_ifs at are with good
    · obtain ⟨rfl,len,bits⟩ := are
      have step : check_space_loop.body count ⟨mapping,i⟩ scratch = ok (cont (⟨mapping,i+1⟩,⟨out⟩)) := by
        simp only [check_space_loop.body,next,lift,bind_ok,bind_tc_ok,uncurry,alloc.vec.Vec.deref_mut,run,core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨r',out',go,is⟩ := ih (i+1) ⟨out⟩ (by omega) (by change count.val ≤ 32 * out.val.length; rw [len]; exact room)
      refine ⟨r',out',by simp only [step,bind_ok]; exact go,is.trans ?_⟩
      rw [List.nodup_cons,List.forall_mem_cons]
      have bits : ∀ n, bit (alloc.vec.Vec.val ⟨out⟩) n = (bit scratch.val n || decide (n = mapping.val[i].val - first)) := bits
      constructor
      · rintro ⟨all,nd⟩
        refine ⟨⟨good,fun v m => ?_⟩,fun m => ?_,nd⟩
        · have := all v m; rw [bits] at this; simp at this; exact ⟨this.1,this.2.1,this.2.2.1⟩
        · have := (all _ m).2.2; rw [bits] at this; simp at this
      · rintro ⟨⟨_,all⟩,out_,nd⟩
        refine ⟨fun v m => ?_,nd⟩
        obtain ⟨a,b,c⟩ := all v m
        refine ⟨a,b,?_⟩
        rw [bits,c]
        have : v ≠ mapping.val[i] := fun e => out_ (e ▸ m)
        have : v.val ≠ mapping.val[i].val := fun e => this (UScalar.eq_of_val_eq e)
        have := good.1
        simp; omega
    · obtain ⟨e,rfl⟩ := are
      refine ⟨.Err e,⟨out⟩,?_,by simp only [reduceCtorEq,false_iff]; rintro ⟨all,_⟩; exact good (all _ (List.mem_cons_self ..))⟩
      simp only [check_space_loop.body,next,lift,bind_ok,bind_tc_ok,uncurry,alloc.vec.Vec.deref_mut,run,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from]

theorem space_run (mapping : Slice Std.U32) (count : Std.Usize) (scratch : alloc.vec.Vec Std.U32) :
    ∃ r out, check_space mapping count scratch = ok (r,out) ∧ (r = .Ok () ↔ Sound mapping.val count.val) := by
  unfold check_space
  have empty : core.slice.Slice.is_empty mapping = ok (decide (mapping.val.length = 0)) := by simp [core.slice.Slice.is_empty]
  by_cases none_ : mapping.val.length = 0
  · refine ⟨.Ok (),scratch,by simp only [empty,none_,decide_true,bind_ok,bind_tc_ok,ite_true],?_⟩
    have : mapping.val = [] := List.eq_nil_of_length_eq_zero none_
    simp [Sound,this]
  obtain ⟨words,div,lo,hi⟩ := Straight.result (UScalar.div_ceil.spec_bounds count 32#usize (by simp))
  simp only [UScalar.ofNatCore_val_eq] at lo hi
  obtain ⟨grown,grow,long⟩ : ∃ grown, (if alloc.vec.Vec.len scratch < words then alloc.vec.Vec.resize core.clone.CloneU32 scratch words 0#u32 else ok scratch) = ok grown ∧
      words.val ≤ grown.val.length := by
    by_cases short : scratch.val.length < words.val
    · obtain ⟨g,run,is⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU32 scratch words 0#u32 rfl)
      exact ⟨g,by rw [ite_eq_left (show alloc.vec.Vec.len scratch < words from short)]; exact run,by rw [is]; simp⟩
    · exact ⟨scratch,by rw [ite_eq_right (show ¬ alloc.vec.Vec.len scratch < words from short)],by omega⟩
  obtain ⟨⟨part,back⟩,cut,_,plen,put⟩ := Straight.result (alloc.vec.Vec.index_mut_RangeTo_spec grown { «end» := words } (by change words.val ≤ grown.val.length; exact long))
  obtain ⟨zero,fill,_,are⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU32 part 0#u32 (by simp))
  have plen : part.length = words.val := plen
  have fresh : (back zero).val = List.replicate words.val 0#u32 ++ grown.val.drop words.val := by
    rw [put,are,plen]
    simp only [List.setSlice!,List.take_zero,List.nil_append,Nat.zero_add,List.length_replicate,Nat.sub_zero]
    rw [show min words.val grown.val.length = words.val by omega]
    simp
  have clear : ∀ n, n < count.val → bit (back zero).val n = false := by
    intro n lt
    unfold bit
    rw [fresh]
    have : n / 32 < words.val := by omega
    simp [List.getD,List.getElem?_append_left,this]
  obtain ⟨r,out,go,is⟩ := loop_run mapping count _ 0 (back zero) rfl (by rw [fresh]; simp; omega)
  refine ⟨r,out,?_,is.trans ?_⟩
  · simp only [empty,none_,decide_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok,core.num.Usize.div_ceil,div,grow,cut,fill,uncurry,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter]
    exact go
  · rw [List.drop_zero]
    unfold Sound
    constructor
    · rintro ⟨all,nd⟩; exact ⟨fun v m => ⟨(all v m).1,(all v m).2.1⟩,nd⟩
    · rintro ⟨all,nd⟩; exact ⟨fun v m => ⟨(all v m).1,(all v m).2,clear _ (by have := all v m; omega)⟩,nd⟩

/-- The check passes exactly if both tables are sound, whatever the bitmaps held and however long they were. -/
theorem check_exact (mapping : Std.Array (alloc.vec.Vec Std.U32) 2#usize) (counts : Std.Array Std.Usize 2#usize) (scratch : Std.Array (alloc.vec.Vec Std.U32) 2#usize) :
    ∃ r out, check_indices mapping counts scratch = ok (r,out) ∧
      (r = .Ok () ↔ Sound mapping.val[0].val counts.val[0].val ∧ Sound mapping.val[1].val counts.val[1].val) := by
  obtain ⟨m0,g0,e0⟩ := Straight.result (Array.index_usize_spec mapping 0#usize (by simp))
  obtain ⟨m1,g1,e1⟩ := Straight.result (Array.index_usize_spec mapping 1#usize (by simp))
  obtain ⟨c0,h0,i0⟩ := Straight.result (Array.index_usize_spec counts 0#usize (by simp))
  obtain ⟨c1,h1,i1⟩ := Straight.result (Array.index_usize_spec counts 1#usize (by simp))
  obtain ⟨⟨s0,back⟩,k0,_⟩ := Straight.result (Array.index_mut_usize_spec scratch 0#usize (by simp))
  obtain ⟨r,out,run,is⟩ := space_run (alloc.vec.Vec.deref m0) c0 s0
  rw [deref_val] at is
  have is : r = .Ok () ↔ Sound mapping.val[0].val counts.val[0].val := by rw [is,e0,i0]; rfl
  unfold check_indices
  cases r with
  | Err e =>
    refine ⟨.Err e,back out,?_,by simp only [reduceCtorEq,false_iff]; exact fun s => absurd (is.mpr s.1) (by simp)⟩
    simp only [g0,h0,k0,run,bind_ok,bind_tc_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from]
  | Ok u =>
    obtain ⟨⟨s1,back1⟩,k1,_⟩ := Straight.result (Array.index_mut_usize_spec (back out) 1#usize (by simp))
    obtain ⟨r1,out1,run1,is1⟩ := space_run (alloc.vec.Vec.deref m1) c1 s1
    rw [deref_val] at is1
    have is1 : r1 = .Ok () ↔ Sound mapping.val[1].val counts.val[1].val := by rw [is1,e1,i1]; rfl
    refine ⟨r1,back1 out1,?_,by rw [is1]; exact ⟨fun s => ⟨is.mp rfl,s⟩,fun s => s.2⟩⟩
    simp only [g0,h0,k0,run,g1,h1,k1,run1,bind_ok,bind_tc_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]

#print axioms check_exact

end IndexCheck
