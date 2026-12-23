import PeIncrGaps
import Straight
import ScanOn
import GapPins

/-! Best fit from a list of cold gaps in order of size: the first gap that the section fits into, at the first aligned
address. What is left of the gap goes back before the gaps of its size. -/
open Aeneas Aeneas.Std Result bald_pe_incr_gaps bald_pe_incr_model
namespace GapTake
set_option linter.unusedSimpArgs false

/-- The least multiple of `align` from `x` on. -/
def up (x align : Nat) : Nat := align * ((x + align - 1) / align)

theorem up_spec (x align : Nat) (pos : 0 < align) : x ≤ up x align ∧ align ∣ up x align ∧ ∀ n, align ∣ n → x ≤ n → up x align ≤ n :=
  UScalar.roundUp_spec x align pos

/-- The aligned start of a gap in an output at `rva`, and the bytes from there to its end. -/
def first (rva align : Nat) (g : SectionState) : Nat := up (rva + g.off.val) align
def room (rva align : Nat) (g : SectionState) : Nat := rva + g.off.val + g.capacity.val - first rva align g

/-- The section fits, and the caller allows the place. -/
def Fits (rva align size : Nat) (allows : Nat → Nat → Bool) (g : SectionState) : Prop :=
  size ≤ room rva align g ∧ allows (first rva align g) (room rva align g) = true

instance (rva align size : Nat) (allows : Nat → Nat → Bool) (g : SectionState) : Decidable (Fits rva align size allows g) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A small section takes its size. One of 256 bytes or more takes a quarter more, if there is room. -/
def taken (size room : Nat) : Nat := min (size + if size < 256 then 0 else size / 4) room

/-- Before the first gap that is not smaller. -/
def insert (l : List SectionState) (g : SectionState) : List SectionState :=
  l.takeWhile (fun x => decide (x.capacity.val < g.capacity.val)) ++ g :: l.dropWhile (fun x => decide (x.capacity.val < g.capacity.val))

abbrev Sorted (l : List SectionState) : Prop := l.Pairwise (·.capacity.val ≤ ·.capacity.val)

theorem insert_sorted {l : List SectionState} (sorted : Sorted l) (g : SectionState) : Sorted (insert l g) := by
  have whole := List.takeWhile_append_dropWhile (p := fun x : SectionState => decide (x.capacity.val < g.capacity.val)) (l := l)
  have low : ∀ x ∈ l.takeWhile (fun x => decide (x.capacity.val < g.capacity.val)), x.capacity.val < g.capacity.val := by
    intro x hx; simpa using List.all_eq_true.mp List.all_takeWhile x hx
  have high : ∀ x ∈ l.dropWhile (fun x => decide (x.capacity.val < g.capacity.val)), g.capacity.val ≤ x.capacity.val := by
    clear whole low
    induction l with
    | nil => simp
    | cons y l ih =>
      obtain ⟨a,b⟩ := List.pairwise_cons.mp sorted
      intro x hx
      by_cases lt : y.capacity.val < g.capacity.val
      · rw [List.dropWhile_cons_of_pos (by simpa using lt)] at hx
        exact ih b x hx
      · rw [List.dropWhile_cons_of_neg (by simpa using lt)] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have := a x hx; omega
  rw [← whole] at sorted
  obtain ⟨s1,s2,s3⟩ := List.pairwise_append.mp sorted
  refine List.pairwise_append.mpr ⟨s1,List.pairwise_cons.mpr ⟨high,s2⟩,?_⟩
  intro x hx y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact Nat.le_of_lt (low x hx)
  · exact s3 x hx y hy

variable {σ T : Type} [Foreign σ]

/-- The short list as a queue, by its two methods. -/
abbrev queue : GapQueue (alloc.vec.Vec FreeGap) where
  take := alloc.vec.VecFreeGap.Insts.Bald_pe_incr_gapsGapQueue.take
  put_back := alloc.vec.VecFreeGap.Insts.Bald_pe_incr_gapsGapQueue.put_back

private theorem viewed (l : alloc.vec.Vec FreeGap) : l.deref.val = l.val := by simp [alloc.vec.Vec.deref]

/-- Where the gaps of at least `k` bytes begin. -/
private theorem cut_at (test : core.ops.function.FnMut Std.U64 FreeGap Bool) (k : Std.U64)
    (call : ∀ x, test.call_mut k x = ok (decide (x.capacity.val < k.val),k)) (l : alloc.vec.Vec FreeGap) (sorted : Sorted l.val) :
    ∃ n u v, core.slice.Slice.partition_point test l.deref k = ok n ∧ l.val = u ++ v ∧ n.val = u.length ∧
      (∀ x ∈ u, x.capacity.val < k.val) ∧ (∀ x ∈ v, k.val ≤ x.capacity.val) ∧
      u = l.val.takeWhile (fun x => decide (x.capacity.val < k.val)) ∧ v = l.val.dropWhile (fun x => decide (x.capacity.val < k.val)) := by
  have side := GapPins.split (fun x : SectionState => x.capacity.val) k.val l.val sorted
  have whole := List.takeWhile_append_dropWhile (p := fun x : SectionState => decide (x.capacity.val < k.val)) (l := l.val)
  generalize l.val.takeWhile (fun x => decide (x.capacity.val < k.val)) = u at side whole ⊢
  generalize l.val.dropWhile (fun x => decide (x.capacity.val < k.val)) = v at whole ⊢
  have len := congrArg List.length whole
  rw [List.length_append] at len
  have run := core.slice.Slice.partition_point.spec test l.deref k u.length (by rw [viewed]; omega) (fun i hi => by
    have e := List.getElem_of_eq (viewed l) hi
    rw [e,call,← side i (by rw [← viewed]; exact hi)])
  obtain ⟨n,run,nv⟩ := Straight.result run
  refine ⟨n,u,v,run,whole.symm,nv,?_,?_,rfl,rfl⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
    have := side i (by omega)
    rw [show l.val[i]'(by omega) = u[i] by simp only [← whole]; exact List.getElem_append_left hi] at this
    simpa [hi] using this
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
    have := side (u.length+i) (by omega)
    rw [show l.val[u.length+i]'(by omega) = v[i] by simp only [← whole]; rw [List.getElem_append_right (by omega)]; simp] at this
    simp at this; omega

private theorem insert_after (u v : List SectionState) (g : SectionState) : (u ++ v).insertIdx u.length g = u ++ g :: v := by
  induction u with
  | nil => simp
  | cons x u ih => simpa using ih

theorem put_exact (l : alloc.vec.Vec FreeGap) (g : FreeGap) (sorted : Sorted l.val) (space : l.val.length < Std.Usize.max) :
    ∃ r, queue.put_back l g = ok r ∧ r.val = insert l.val g := by
  obtain ⟨at_,u,v,run,whole,pos,_,_,ud,vd⟩ := cut_at GapQueueVecFreeGap.put_back.closure.Insts.CoreOpsFunctionFnMutTupleShared2FreeGapBool g.capacity (fun _ => rfl) l sorted
  have len := congrArg List.length whole
  rw [List.length_append] at len
  have flat : (alloc.vec.Vec.len l).val = l.val.length := by simp
  change ∃ r, alloc.vec.VecFreeGap.Insts.Bald_pe_incr_gapsGapQueue.put_back l g = ok r ∧ _
  simp only [alloc.vec.VecFreeGap.Insts.Bald_pe_incr_gapsGapQueue.put_back,run,bind_ok,insert,← ud,← vd]
  by_cases last : at_ = alloc.vec.Vec.len l
  · obtain ⟨r,push,rv⟩ := Straight.result (alloc.vec.Vec.push_spec l g space)
    have none : v = [] := List.eq_nil_of_length_eq_zero (by have := congrArg UScalar.val last; omega)
    exact ⟨r,by rw [ite_eq_left last]; exact push,by rw [rv,whole,none]; simp⟩
  · have before : at_.val < l.val.length := by
      have : at_.val ≠ (alloc.vec.Vec.len l).val := fun e => last (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨r,put,rv⟩ := Straight.result (alloc.vec.Vec.insert_spec l at_ g (by have : l.length = l.val.length := rfl; omega) space)
    refine ⟨r,by rw [ite_eq_right last]; exact put,?_⟩
    rw [rv,whole,pos,insert_after]

/-- The queue gives the first gap that passes the test, of those that are big enough. -/
theorem get_exact (test : core.ops.function.Fn T FreeGap Bool) (p : T) (key : SectionState → Bool) (l : alloc.vec.Vec FreeGap) (size : Std.U64)
    (sorted : Sorted l.val) (call : ∀ g ∈ l.val, size.val ≤ g.capacity.val → test.FnMutInst.call_mut p g = ok (key g,p)) :
    ∃ r rest, queue.take test l size p = ok (r,rest) ∧
      match r with
      | none => rest = l ∧ ∀ g ∈ l.val, size.val ≤ g.capacity.val → key g = false
      | some g => ∃ a b, l.val = a ++ g :: b ∧ rest.val = a ++ b ∧ size.val ≤ g.capacity.val ∧ key g = true ∧
          ∀ x ∈ a, size.val ≤ x.capacity.val → key x = false := by
  obtain ⟨start,u,v,run,whole,pos,low,high,_,_⟩ :=
    cut_at (GapQueueVecFreeGap.take.closure.Insts.CoreOpsFunctionFnMutTupleShared2FreeGapBool test) size (fun _ => rfl) l sorted
  have len := congrArg List.length whole
  have top := l.property
  rw [List.length_append] at len
  obtain ⟨big,tail,bv⟩ : ∃ big : Slice FreeGap, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice FreeGap) l {start := start} = ok big ∧
      big.val = v := by
    have le : start ≤ l.slice.length := by change start.val ≤ l.val.length; omega
    refine ⟨l.slice.drop start,?_,?_⟩
    · change core.slice.index.SliceIndexRangeFromUsizeSlice.index _ _ = _
      unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index
      exact ite_eq_left le
    · have : (l.slice.drop start).val = l.val.drop start.val := by simp; rfl
      rw [this,whole,pos,List.drop_left]
  obtain ⟨r,j,find,are⟩ := ScanOn.position test.FnMutInst p key big (by
    intro x hx
    rw [bv] at hx
    exact call x (by rw [whole]; simp [hx]) (high x hx))
  rw [bv] at are
  change ∃ r rest, alloc.vec.VecFreeGap.Insts.Bald_pe_incr_gapsGapQueue.take test l size p = _ ∧ _
  unfold alloc.vec.VecFreeGap.Insts.Bald_pe_incr_gapsGapQueue.take
  simp only [run,tail,core.slice.Slice.iter,find,bind_ok,uncurry,core.option.Try.branch]
  cases r with
  | none =>
    refine ⟨none,l,by simp [core.option.FromResidual.from_residual],rfl,?_⟩
    intro g hg big
    rw [whole] at hg
    rcases List.mem_append.mp hg with h | h
    · have := low g h; omega
    · exact are g h
  | some m =>
    obtain ⟨a,x,b,shape,mv,miss,hit⟩ := are
    subst shape
    simp only [List.length_append,List.length_cons] at len
    obtain ⟨at_,add,wrap,av⟩ := Straight.plusSize start m (by omega)
    obtain ⟨⟨g,rest⟩,remove,gv,rv⟩ := Straight.result (alloc.vec.Vec.remove_spec l at_ (by omega))
    have here : at_.val = (u ++ a).length := by rw [List.length_append]; omega
    have split : l.val = (u ++ a) ++ x :: b := by rw [whole,List.append_assoc]
    have gx : g = x := by
      have e : l.val[at_.val]? = some x := by rw [split,here,List.getElem?_append_right (Nat.le_refl _)]; simp
      rw [List.getElem?_eq_getElem (by omega)] at e
      exact gv.trans (Option.some.inj e)
    subst gx
    refine ⟨some g,rest,by simp only [add,wrap,lift,bind_ok,remove,uncurry],u ++ a,b,split,?_,high g (by simp),hit,?_⟩
    · have rv : rest.val = l.val.eraseIdx at_.val := rv
      rw [rv,here,split,List.eraseIdx_append_of_length_le (Nat.le_refl _)]; simp
    · intro y hy enough
      rcases List.mem_append.mp hy with h | h
      · have := low y h; omega
      · exact miss y h

/-- The gaps lie inside 64 bits, also after rounding up. -/
def Sound (rva align : Nat) (g : SectionState) : Prop :=
  rva + g.off.val + g.capacity.val ≤ Std.U64.max ∧ first rva align g ≤ Std.U64.max

/-- `key` names what is left of a gap by its address. The theorem holds for any names. -/
theorem take_exact (inst : core.ops.function.Fn T (Std.U64 × Std.U64) Bool) (holds : T) (allows : Nat → Nat → Bool)
    (gaps : alloc.vec.Vec FreeGap) (split : alloc.vec.Vec SectionState) (out : Std.U32) (rva align size : Std.U64)
    (names : Std.U64 → alloc.vec.Vec Std.U8) (named : ∀ x, key x = ok (names x))
    (asked : ∀ x y : Std.U64, inst.call holds (x,y) = ok (allows x.val y.val))
    (sorted : Sorted gaps.val) (sound : ∀ g ∈ gaps.val, Sound rva.val align.val g) (pos : 0 < align.val) (some_ : 0 < size.val)
    (slack : size.val + size.val / 4 ≤ Std.U64.max) (space : split.val.length < Std.Usize.max) :
    ∃ r gaps' split', Gaps.take_from queue inst gaps split (out,rva) align size holds = ok (r,gaps',split') ∧ Sorted gaps'.val ∧
      match r with
      | none => gaps' = gaps ∧ split' = split ∧ ∀ g ∈ gaps.val, ¬ Fits rva.val align.val size.val allows g
      | some (off,capacity,used) => ∃ a g b, gaps.val = a ++ g :: b ∧ (∀ x ∈ a, ¬ Fits rva.val align.val size.val allows x) ∧
          Fits rva.val align.val size.val allows g ∧ used = g.key ∧ rva.val + off.val = first rva.val align.val g ∧
          capacity.val = taken size.val (room rva.val align.val g) ∧
          if capacity.val = room rva.val align.val g then gaps'.val = a ++ b ∧ split' = split
          else ∃ rest : SectionState, gaps'.val = insert (a ++ b) rest ∧ split'.val = split.val ++ [rest] ∧ rest.out = out ∧
            rest.off.val = off.val + capacity.val ∧ rest.capacity.val = room rva.val align.val g - capacity.val ∧
            rest.len = rest.capacity ∧ ∃ x : Std.U64, x.val = rva.val + rest.off.val ∧ rest.key = names x := by
  have wide : ∀ x : Std.U64, x.val ≤ Std.U64.max := fun x => by scalar_tac
  have rounds : ∀ (g : SectionState) (base : Std.U64), base.val = rva.val + g.off.val → Sound rva.val align.val g →
      ∃ s, core.num.U64.next_multiple_of base align = ok s ∧ s.val = first rva.val align.val g := by
    intro g base bv ⟨_,h⟩
    have spec := UScalar.checked_next_multiple_of_spec base align
    change ∃ s, UScalar.next_multiple_of base align = ok s ∧ _
    unfold UScalar.next_multiple_of
    have same : UScalar.roundUp base.val align.val = first rva.val align.val g := by rw [bv]; rfl
    cases e : UScalar.checked_next_multiple_of base align with
    | none =>
      rw [e] at spec
      rcases spec with spec | spec
      · omega
      · rw [same] at spec
        have : UScalar.max .U64 = Std.U64.max := by simp [UScalar.max,U64.max_eq]
        omega
    | some s =>
      rw [e] at spec
      exact ⟨s,rfl,spec.2.trans same⟩
  have test : ∀ g ∈ gaps.val, size.val ≤ g.capacity.val →
      (Gaps.take_from.closure.Insts.CoreOpsFunctionFnTupleShared6FreeGapBool queue inst).FnMutInst.call_mut (rva,align,size,holds) g =
        ok (decide (Fits rva.val align.val size.val allows g),(rva,align,size,holds)) := by
    intro g hg _
    obtain ⟨inside,top⟩ := sound g hg
    obtain ⟨base,add,wrap,bv⟩ := Straight.plus64 rva g.off (by omega)
    obtain ⟨s,round,sv⟩ := rounds g base bv ⟨inside,top⟩
    obtain ⟨e,add',wrap',ev⟩ := Straight.plus64 base g.capacity (by omega)
    have left : (core.num.U64.saturating_sub e s).val = room rva.val align.val g := by
      have : (core.num.U64.saturating_sub e s).val = e.val - s.val := by
        change (BitVec.ofNat 64 (max 0 (e.val - s.val))).toNat = _
        have := wide e
        rw [BitVec.toNat_ofNat,Nat.max_eq_right (Nat.zero_le _),Nat.mod_eq_of_lt (by rw [U64.max_eq] at this; omega)]
      rw [this,ev,bv,sv]; rfl
    dsimp only [Gaps.take_from.closure.Insts.CoreOpsFunctionFnTupleShared6FreeGapBool,Gaps.take_from.closure.Insts.CoreOpsFunctionFnMutTupleShared6FreeGapBool]
    unfold Gaps.take_from.closure.Insts.CoreOpsFunctionFnMutTupleShared6FreeGapBool.call_mut Gaps.take_from.closure.Insts.CoreOpsFunctionFnTupleShared6FreeGapBool.call
    simp only [uncurry,add,wrap,round,add',wrap',lift,bind_ok,asked,left,sv,UScalar.le_equiv,Fits]
    by_cases h : size.val ≤ room rva.val align.val g <;> by_cases k : allows (first rva.val align.val g) (room rva.val align.val g) = true <;> simp [h,k] <;> rfl
  obtain ⟨r,rest,get,are⟩ := get_exact (Gaps.take_from.closure.Insts.CoreOpsFunctionFnTupleShared6FreeGapBool queue inst)
    (rva,align,size,holds) _ gaps size sorted test
  -- A gap that is too small for the section has too little room as well.
  have small : ∀ g : SectionState, room rva.val align.val g ≤ g.capacity.val := by
    intro g
    have := (up_spec (rva.val + g.off.val) align.val pos).1
    unfold room first; omega
  have reject : ∀ g : SectionState, (size.val ≤ g.capacity.val → decide (Fits rva.val align.val size.val allows g) = false) →
      ¬ Fits rva.val align.val size.val allows g := by
    intro g h fits
    have := h (Nat.le_trans fits.1 (small g))
    simp [fits] at this
  have get : alloc.vec.VecFreeGap.Insts.Bald_pe_incr_gapsGapQueue.take
      (Gaps.take_from.closure.Insts.CoreOpsFunctionFnTupleShared6FreeGapBool queue inst) gaps size (rva,align,size,holds) = ok (r,rest) := get
  unfold Gaps.take_from
  simp only [uncurry]
  cases r with
  | none =>
    obtain ⟨rfl,miss⟩ := are
    refine ⟨none,rest,split,?_,sorted,rfl,rfl,fun g hg => reject g (miss g hg)⟩
    simp only [get,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual,uncurry]
  | some g =>
    obtain ⟨a,b,shape,left,big,yes,miss⟩ := are
    have hg : g ∈ gaps.val := by rw [shape]; simp
    have fits : Fits rva.val align.val size.val allows g := by simpa using yes
    obtain ⟨inside,top⟩ := sound g hg
    obtain ⟨base,add,wrap,bv⟩ := Straight.plus64 rva g.off (by omega)
    obtain ⟨s,round,sv⟩ := rounds g base bv ⟨inside,top⟩
    obtain ⟨e,add',wrap',ev⟩ := Straight.plus64 base g.capacity (by omega)
    have lo : rva.val + g.off.val ≤ s.val := by rw [sv]; exact (up_spec _ align.val pos).1
    have rm : room rva.val align.val g = e.val - s.val := by rw [ev,bv,sv]; rfl
    have enough := fits.1
    obtain ⟨extra,quarter,xv⟩ : ∃ x : Std.U64, (if size < 256#u64 then ok 0#u64 else size / 4#u64) = ok x ∧
        x.val = if size.val < 256 then 0 else size.val / 4 := by
      by_cases h : size.val < 256
      · exact ⟨0#u64,by rw [ite_eq_left (show size < 256#u64 from h)],by rw [ite_eq_left h]; rfl⟩
      · obtain ⟨z,div,zv⟩ := UScalar.div_spec size (y := 4#u64) (by decide)
        exact ⟨z,by rw [ite_eq_right (show ¬ size < 256#u64 from h)]; exact div,by rw [ite_eq_right h]; exact zv⟩
    have xs : extra.val ≤ size.val / 4 := by rw [xv]; split <;> omega
    obtain ⟨want,add2,wrap2,wv⟩ := Straight.plus64 size extra (by omega)
    obtain ⟨space_,sub,wsub,spv⟩ := Straight.minus64 e s (by omega)
    obtain ⟨c,cdef⟩ : ∃ c, c = core.cmp.impls.OrdU64.min want space_ := ⟨_,rfl⟩
    have cv : c.val = taken size.val (room rva.val align.val g) := by
      rw [cdef,core.cmp.impls.OrdU64.min_val,wv,spv,xv,rm]; rfl
    have cs : c.val ≤ e.val - s.val := by rw [cv,rm]; exact Nat.min_le_right ..
    have ew := wide e
    obtain ⟨after,add3,wrap3,fv⟩ := Straight.plus64 s c (by omega)
    obtain ⟨off,sub4,wsub4,ov⟩ := Straight.minus64 s rva (by omega)
    have rest_sorted : Sorted (a ++ b) := by
      rw [shape] at sorted
      exact sorted.sublist (List.Sublist.append_left (List.sublist_cons_self g b) a)
    have len := congrArg List.length shape
    have most := gaps.property
    simp only [List.length_append,List.length_cons] at len
    by_cases full : c.val = room rva.val align.val g
    · refine ⟨some (off,c,g.key),rest,split,?_,by rw [left]; exact rest_sorted,a,g,b,shape,fun x hx => reject x (miss x hx),fits,rfl,by omega,cv,?_⟩
      · simp only [get,bind_ok,uncurry,core.option.Try.branch,add,wrap,round,add',wrap',quarter,add2,wrap2,sub,wsub,lift,← cdef,add3,wrap3,sub4,wsub4]
        rw [ite_eq_right (show ¬ after < e by change ¬ after.val < e.val; omega)]
        simp only [uncurry,bind_ok]
      · rw [ite_eq_left full]; exact ⟨left,rfl⟩
    · obtain ⟨len_,sub5,wsub5,lv⟩ := Straight.minus64 space_ c (by omega)
      obtain ⟨at_,sub6,wsub6,av⟩ := Straight.minus64 after rva (by omega)
      let left_ : SectionState := ⟨names after,out,at_,len_,len_⟩
      have same : bald_pe_incr_model.SectionState.Insts.CoreCloneClone.clone left_ = ok left_ := by
        have run : alloc.vec.CloneVec.clone core.clone.CloneU8 (names after) = ok (names after) := by
          obtain ⟨v,copied,same⟩ := Straight.result (Slice.clone_spec (s := (names after).slice) (clone := core.clone.CloneU8.clone) fun _ _ => rfl)
          refine Straight.pass copied _ |>.trans ?_
          rw [← same]
        simp only [bald_pe_incr_model.SectionState.Insts.CoreCloneClone.clone,left_,run,lift,bind_ok]
      obtain ⟨more,put,mv⟩ := put_exact rest left_ (by rw [left]; exact rest_sorted) (by rw [left,List.length_append]; omega)
      obtain ⟨split',push,pv⟩ := Straight.result (alloc.vec.Vec.push_spec split left_ space)
      refine ⟨some (off,c,g.key),more,split',?_,by rw [mv,left]; exact insert_sorted rest_sorted _,a,g,b,shape,fun x hx => reject x (miss x hx),fits,rfl,by omega,cv,?_⟩
      · simp only [get,bind_ok,uncurry,core.option.Try.branch,add,wrap,round,add',wrap',quarter,add2,wrap2,sub,wsub,lift,← cdef,add3,wrap3,sub4,wsub4]
        rw [ite_eq_left (show after < e by change after.val < e.val; omega)]
        simp only [sub5,wsub5,sub6,wsub6,named,bind_ok]
        simp only [show (⟨names after,out,at_,len_,len_⟩ : SectionState) = left_ from rfl,same,push,bind_ok]
        rw [show alloc.vec.VecFreeGap.Insts.Bald_pe_incr_gapsGapQueue.put_back rest left_ = ok more from put]
        simp only [push,bind_ok,uncurry]
      · rw [ite_eq_right full]
        exact ⟨left_,by rw [mv,left],pv,rfl,by change at_.val = _; omega,by change len_.val = _; omega,rfl,after,by change _ = rva.val + at_.val; omega,rfl⟩

#print axioms insert_sorted
#print axioms get_exact
#print axioms take_exact
end GapTake
