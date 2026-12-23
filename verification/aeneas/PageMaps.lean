import PageRuns

/-! Both copies of the free-page map of a new PDB mark as used exactly the pages that the file has. A set bit means free. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pdb_msf_write
namespace PageMaps
set_option linter.unusedSimpArgs false

/-- The bits of byte `k` of the map in interval `i` that stand for pages of the file. A map has a bit for each of `8 * size` pages, though the
next one comes after `size` pages. -/
def used (count size i k : Nat) : Nat := min 8 (count - (8 * size * i + 8 * k))

/-- Clear the low `n` bits. -/
def clear (n x : Nat) : Nat := x / 2 ^ n * 2 ^ n

/-- The byte at `p`: page `p / size` of the file is a map if it is the second or third of its interval. -/
def marked (count size p x : Nat) : Nat :=
  if p / size % size = 1 ∨ p / size % size = 2 then clear (used count size (p / size / size) (p % size)) x else x

private theorem clear_none (x : Nat) : clear 0 x = x := by simp [clear]
private theorem clear_all {x : Nat} (h : x < 256) : clear 8 x = 0 := by unfold clear; omega

private theorem masks (x : Std.U8) (t : Std.Usize) (lt : t.val < 8) : ∃ m : Std.U8, core.num.U8.MAX <<< t = ok m ∧
    Std.U8.wrapping_shl core.num.U8.MAX (UScalar.cast .U32 t) = m ∧ (x &&& m).val = clear t.val x.val := by
  have all : ∀ n : Fin 8, ∀ v : BitVec 8, (v &&& (255#8 <<< n.val)).toNat = clear n.val v.toNat := by decide +kernel
  refine ⟨⟨255#8 <<< t.val⟩,?_,?_,all ⟨t.val,lt⟩ x.bv⟩
  · change UScalar.shiftLeft core.num.U8.MAX t.val = _
    unfold UScalar.shiftLeft
    rw [ite_eq_left (show t.val < UScalarTy.U8.numBits from lt)]
    rfl
  · apply (UScalar.eq_equiv_bv_eq _ _).mpr
    have c : (UScalar.cast .U32 t).val = t.val := by simp; omega
    change (255#8) <<< ((UScalar.cast .U32 t).val % 8) = 255#8 <<< t.val
    rw [c,Nat.mod_eq_of_lt lt]

private theorem same {α} (l : List α) (k : Nat) (x : List α) (room : k+x.length ≤ l.length) (p : Nat) :
    (l.setSlice! k x)[p]? = if k ≤ p ∧ p < k + x.length then x[p-k]? else l[p]? := by
  have fits : min x.length (l.length-k) = x.length := by omega
  simp only [List.setSlice!,fits,List.take_length]
  have t : (l.take k).length = k := by simp; omega
  split_ifs with h
  · rw [List.append_assoc,List.getElem?_append_right (by omega),t,List.getElem?_append_left (by omega)]
  · by_cases low : p < k
    · rw [List.append_assoc,List.getElem?_append_left (by omega),List.getElem?_take_of_lt low]
    · rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop]
      congr 1; simp; omega

/-- The values of the bytes. -/
def bytes (s : Slice Std.U8) (p : Nat) : Nat := (s.val[p]?.map (·.val)).getD 0

/-- Filling the range from `k` to `n` with zeros. -/
private theorem zeros (out : Slice Std.U8) (k n : Std.Usize) (w : Nat) (is : n.val = k.val+w) (room : k.val+w ≤ out.val.length) :
    ∃ a back z r, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
        {start := k, «end» := n} = ok (a,back) ∧
      core.slice.Slice.fill core.clone.CloneU8 a 0#u8 = ok z ∧
      back z = r ∧ r.val.length = out.val.length ∧ ∀ p, bytes r p = if k.val ≤ p ∧ p < k.val + w then 0 else bytes out p := by
  obtain ⟨⟨a,back⟩,cut,_,len,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨k,n⟩ out
      (by change k.val ≤ n.val; omega) (by change n.val ≤ out.val.length; omega))
  obtain ⟨z,fill,_,are⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 a 0#u8 (by simp))
  have wide : a.length = w := by
    have : a.length = n.val - k.val := len
    omega
  rw [wide] at are
  refine ⟨a,back,z,_,cut,fill,rfl,by rw [put]; simp,fun p => ?_⟩
  unfold bytes
  rw [put,Slice.setSlice!_val,are,same _ _ _ (by simp; omega) p]
  simp only [List.length_replicate]
  split_ifs with h
  · rw [List.getElem?_replicate_of_lt (by omega)]; rfl
  · rfl

/-- One copy of the map of interval `i`. -/
private theorem copy_ (out : Slice Std.U8) (size i whole tail slot : Std.Usize) (rest : List Std.Usize) (count : Nat)
    (n : Nat) (split : n = whole.val * 8 + tail.val) (low : tail.val < 8) (is : n = min (count - 8 * size.val * i.val) (8 * size.val))
    (pos : 0 < size.val) (room : (i.val * size.val + slot.val) * size.val + size.val ≤ out.val.length) :
    ∃ out', write.mark_pages_used_loop0_loop0.body size i whole tail ⟨slot::rest⟩ out = ok (cont (⟨rest⟩,out')) ∧
      out'.val.length = out.val.length ∧
      ∀ p, bytes out' p = if p / size.val = i.val * size.val + slot.val then clear (used count size.val i.val (p % size.val)) (bytes out p) else bytes out p := by
  have top : out.val.length ≤ Std.Usize.max := out.property
  have le1 : i.val * size.val + slot.val ≤ (i.val * size.val + slot.val) * size.val := Nat.le_mul_of_pos_right _ pos
  obtain ⟨a,ra,wa,va⟩ := Straight.timesSize i size (by omega)
  obtain ⟨b,rb,wb,vb⟩ := Straight.plusSize a slot (by omega)
  obtain ⟨c,rc,wc,vc⟩ := Straight.timesSize b size (by rw [vb,va]; omega)
  have vc : c.val = (i.val * size.val + slot.val) * size.val := by rw [vc,vb,va]
  have place : ∀ p, p / size.val = i.val * size.val + slot.val ↔ c.val ≤ p ∧ p < c.val + size.val := by
    intro p
    rw [Nat.div_eq_iff pos,vc]; omega
  have offset : ∀ p, c.val ≤ p ∧ p < c.val + size.val → p % size.val = p - c.val := by
    intro p h
    obtain ⟨k,rfl⟩ : ∃ k, p = c.val + k := ⟨p-c.val,by omega⟩
    rw [vc,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]; omega
  have small : ∀ p, bytes out p < 256 := by
    intro p
    unfold bytes
    cases out.val[p]? with
    | none => decide
    | some x => exact x.bv.isLt
  obtain ⟨n2,r2,w2,v2⟩ := Straight.plusSize c whole (by omega)
  -- The whole bytes.
  obtain ⟨out1,go1,len1,are1⟩ : ∃ out1, (if whole != 0#usize then do
        let (s,back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out {start := c, «end» := n2}
        let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
        ok (back s1)
      else ok out) = ok out1 ∧ out1.val.length = out.val.length ∧ ∀ p, bytes out1 p = if c.val ≤ p ∧ p < c.val + whole.val then 0 else bytes out p := by
    by_cases z : whole.val = 0
    · have : whole = 0#usize := UScalar.eq_of_val_eq z
      refine ⟨out,by simp [this],rfl,fun p => ?_⟩
      rw [ite_eq_right (by omega)]
    · have : whole ≠ 0#usize := fun e => z (by rw [e]; rfl)
      obtain ⟨s,back,s1,r,cut,fill,put,len,are⟩ := zeros out c n2 whole.val v2 (by omega)
      exact ⟨r,by simp only [bne_iff_ne,ne_eq,this,not_false_eq_true,ite_true,cut,fill,bind_ok,bind_tc_ok,uncurry,put],len,are⟩
  -- The bits of the last byte.
  by_cases z : tail.val = 0
  · have : tail = 0#usize := UScalar.eq_of_val_eq z
    refine ⟨out1,?_,len1,fun p => ?_⟩
    · subst this
      simp only [write.mark_pages_used_loop0_loop0.body,core.array.iter.IntoIter.next,bind_ok,bind_tc_ok,uncurry,lift,ra,wa,rb,wb,rc,wc,r2,w2,go1]
      rfl
    · rw [are1]
      by_cases h : c.val ≤ p ∧ p < c.val + size.val
      · rw [ite_eq_left ((place p).mpr h),offset p h]
        by_cases k : p < c.val + whole.val
        · rw [ite_eq_left ⟨h.1,k⟩,show used count size.val i.val (p - c.val) = 8 by unfold used; omega,clear_all (small p)]
        · rw [ite_eq_right (by omega),show used count size.val i.val (p - c.val) = 0 by unfold used; omega,clear_none]
      · rw [ite_eq_right (by omega),ite_eq_right (fun e => h ((place p).mp e))]
  · have : tail ≠ 0#usize := fun e => z (by rw [e]; rfl)
    simp only [bne_iff_ne,ne_eq] at go1
    have inside : n2.val < out1.val.length := by omega
    obtain ⟨x,get,xv⟩ := Straight.result (Slice.index_usize_spec out1 n2 inside)
    obtain ⟨m,shift,wrap,mv⟩ := masks x tail low
    obtain ⟨out2,put,o2⟩ := Straight.result (Slice.update_spec out1 n2 (x &&& m) inside)
    refine ⟨out2,?_,by rw [o2]; simpa using len1,fun p => ?_⟩
    · simp only [write.mark_pages_used_loop0_loop0.body,core.array.iter.IntoIter.next,bind_ok,bind_tc_ok,uncurry,lift,ra,wa,rb,wb,rc,wc,r2,w2,go1,
        bne_iff_ne,ne_eq,this,not_false_eq_true,ite_true,shift,wrap,get,put]
    · have old : bytes out1 n2.val = x.val := by
        unfold bytes
        rw [List.getElem?_eq_getElem inside,xv]; rfl
      have new : bytes out2 p = if p = n2.val then clear tail.val x.val else bytes out1 p := by
        rw [o2]
        unfold bytes
        rw [Slice.set_val_eq,List.getElem?_set]
        by_cases h : n2.val = p
        · subst h; rw [ite_eq_left rfl,ite_eq_left inside,ite_eq_left rfl]; exact mv
        · rw [ite_eq_right h,ite_eq_right (fun e => h e.symm)]
      rw [new]
      have oldv := are1 n2.val
      rw [ite_eq_right (by omega),old] at oldv
      by_cases h : c.val ≤ p ∧ p < c.val + size.val
      · rw [ite_eq_left ((place p).mpr h),offset p h]
        by_cases e : p = n2.val
        · subst e
          rw [ite_eq_left rfl,oldv,show used count size.val i.val (n2.val - c.val) = tail.val by unfold used; omega]
        rw [ite_eq_right e,are1]
        by_cases k : p < c.val + whole.val
        · rw [ite_eq_left ⟨h.1,k⟩,show used count size.val i.val (p - c.val) = 8 by unfold used; omega,clear_all (small p)]
        · rw [ite_eq_right (by omega),show used count size.val i.val (p - c.val) = 0 by unfold used; omega,clear_none]
      · rw [ite_eq_right (by omega),are1,ite_eq_right (by omega),ite_eq_right (fun e => h ((place p).mp e))]

/-- Both copies of the map of interval `i`. -/
private theorem interval (out : Slice Std.U8) (size i whole tail : Std.Usize) (count : Nat)
    (n : Nat) (split : n = whole.val * 8 + tail.val) (low : tail.val < 8) (is : n = min (count - 8 * size.val * i.val) (8 * size.val))
    (pos : 0 < size.val) (room : (i.val * size.val + 2) * size.val + size.val ≤ out.val.length) :
    ∃ out', write.mark_pages_used_loop0_loop0 ⟨[1#usize,2#usize]⟩ out size i whole tail = ok out' ∧
      out'.val.length = out.val.length ∧
      ∀ p, bytes out' p = if p / size.val = i.val * size.val + 1 ∨ p / size.val = i.val * size.val + 2 then
        clear (used count size.val i.val (p % size.val)) (bytes out p) else bytes out p := by
  have one : (1#usize : Std.Usize).val = 1 := rfl
  have two : (2#usize : Std.Usize).val = 2 := rfl
  have less : (i.val * size.val + 1) * size.val ≤ (i.val * size.val + 2) * size.val := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨a,ra,la,aa⟩ := copy_ out size i whole tail 1#usize [2#usize] count n split low is pos (by rw [one]; omega)
  obtain ⟨b,rb,lb,ab⟩ := copy_ a size i whole tail 2#usize [] count n split low is pos (by rw [two,la]; omega)
  refine ⟨b,?_,by rw [lb,la],fun p => ?_⟩
  · unfold write.mark_pages_used_loop0_loop0
    rw [loop.eq_def]
    simp only [ra,bind_ok]
    rw [loop.eq_def]
    simp only [rb,bind_ok]
    rw [loop.eq_def]
    simp only [write.mark_pages_used_loop0_loop0.body,core.array.iter.IntoIter.next,bind_ok,bind_tc_ok,uncurry]
  · rw [ab,aa,one,two]
    by_cases x : p / size.val = i.val * size.val + 1
    · rw [ite_eq_right (by omega),ite_eq_left x,ite_eq_left (.inl x)]
    · by_cases y : p / size.val = i.val * size.val + 2
      · rw [ite_eq_left y,ite_eq_right x,ite_eq_left (.inr y)]
      · rw [ite_eq_right y,ite_eq_right x,ite_eq_right (by omega)]

private theorem at_slot {size i s q : Nat} (h : s < size) : q = i * size + s ↔ q / size = i ∧ q % size = s := by
  constructor
  · rintro rfl
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.add_mul_mod_self_right,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    exact ⟨by omega,rfl⟩
  · rintro ⟨rfl,rfl⟩
    have := Nat.div_add_mod q size
    rw [Nat.mul_comm] at this; exact this.symm

private theorem intervals (count size span : Std.Usize) (is : span.val = size.val * 8) (wide : 3 ≤ size.val) (file : 3 ≤ count.val) (hi : Std.Usize)
    (last : ∀ i, i < hi.val → 8 * size.val * i < count.val) (n : Nat) :
    ∀ (lo : Std.Usize) (out : Slice Std.U8), hi.val - lo.val = n → count.val * size.val ≤ out.val.length →
      ∃ out', write.mark_pages_used_loop0 ⟨lo,hi⟩ out count size span = ok out' ∧ out'.val.length = out.val.length ∧
        ∀ p, bytes out' p = if lo.val ≤ p / size.val / size.val ∧ p / size.val / size.val < hi.val then marked count.val size.val p (bytes out p) else bytes out p := by
  induction n with
  | zero =>
    intro lo out len _
    obtain ⟨⟨_,_⟩,run,rfl,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_none_spec ⟨lo,hi⟩ (by dsimp; omega))
    refine ⟨out,?_,rfl,fun p => by rw [ite_eq_right (by omega)]⟩
    unfold write.mark_pages_used_loop0
    rw [loop.eq_def]
    simp only [write.mark_pages_used_loop0.body,run,bind_ok,bind_tc_ok,uncurry]
  | succ n ih =>
    intro lo out len room
    obtain ⟨⟨_,j,e⟩,run,rfl,jv,hi'⟩ :=
      Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨lo,hi⟩ (by dsimp; omega))
    change e = hi at hi'
    subst hi'
    change j.val = lo.val + 1 at jv
    have start := last lo.val (by omega)
    have cm : count.val ≤ Std.Usize.max := by scalar_tac
    have ord : lo.val * span.val = 8 * size.val * lo.val := by rw [is]; ring
    obtain ⟨a,ra,wa,va⟩ := Straight.timesSize lo span (by omega)
    obtain ⟨b,rb,wb,vb⟩ := Straight.minusSize count a (by omega)
    obtain ⟨whole,rw_,vw⟩ := UScalar.div_spec (core.cmp.impls.OrdUsize.min b span) (y := 8#usize) (by decide)
    obtain ⟨tail,rt,vt⟩ := Straight.result (UScalar.rem_spec (core.cmp.impls.OrdUsize.min b span) (y := 8#usize) (by decide))
    have eight : (8#usize : Std.Usize).val = 8 := rfl
    have mv : (core.cmp.impls.OrdUsize.min b span).val = min (count.val - 8 * size.val * lo.val) (8 * size.val) := by
      rw [core.cmp.impls.OrdUsize.min_val,vb,va,ord,is]; congr 1; omega
    rw [eight] at vw vt
    have third : (lo.val * size.val + 2) * size.val + size.val ≤ count.val * size.val := by
      have : lo.val * size.val + 3 ≤ count.val := by
        have e : 8 * size.val * lo.val = 8 * (lo.val * size.val) := by ring
        rcases Nat.eq_zero_or_pos lo.val with z | z
        · rw [z]; omega
        · have := Nat.mul_le_mul z wide; omega
      calc _ = (lo.val * size.val + 3) * size.val := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ this
    obtain ⟨o,ro,lo_,ao⟩ := interval out size lo whole tail count.val (core.cmp.impls.OrdUsize.min b span).val (by omega) (by omega) mv (by omega) (by omega)
    obtain ⟨o',go,lo',ao'⟩ := ih j o (by omega) (by rw [lo_]; exact room)
    refine ⟨o',?_,by rw [lo',lo_],fun p => ?_⟩
    · unfold write.mark_pages_used_loop0
      rw [loop.eq_def]
      have step : write.mark_pages_used_loop0.body count size span ⟨lo,e⟩ out = ok (cont (⟨j,e⟩,o)) := by
        simp only [write.mark_pages_used_loop0.body,run,bind_ok,bind_tc_ok,uncurry,lift,ra,wa,rb,wb,rw_,rt,core.array.iter.IntoIter.into_iter]
        change (do let out1 ← write.mark_pages_used_loop0_loop0 ⟨[1#usize,2#usize]⟩ out size lo whole tail; ok (cont (_,out1))) = _
        rw [ro]
        simp only [bind_ok,bind_tc_ok]
      simp only [step,bind_ok]
      exact go
    · rw [ao',ao,jv]
      simp only [at_slot (i := lo.val) (q := p / size.val) (show 1 < size.val by omega),at_slot (i := lo.val) (q := p / size.val) (show 2 < size.val by omega)]
      unfold marked
      generalize p / size.val / size.val = i, p / size.val % size.val = s
      by_cases h : i = lo.val
      · subst h
        rw [ite_eq_right (show ¬ (lo.val + 1 ≤ lo.val ∧ lo.val < e.val) by omega),ite_eq_left (show lo.val ≤ lo.val ∧ lo.val < e.val by omega)]
        simp
      · by_cases k : lo.val + 1 ≤ i ∧ i < e.val
        · rw [ite_eq_left k,ite_eq_left (show lo.val ≤ i ∧ i < e.val by omega)]
          simp only [h,false_and,or_self,ite_false]
        · rw [ite_eq_right k,ite_eq_right (show ¬ (lo.val ≤ i ∧ i < e.val) by omega)]
          simp only [h,false_and,or_self,ite_false]

/-- In a file of any size, the maps' bits for its pages become clear, and every other bit stays as it was. -/
theorem marks_exact (out : Slice Std.U8) (count size : Std.Usize) (wide : 3 ≤ size.val) (word : size.val * 8 ≤ Std.Usize.max)
    (file : 3 ≤ count.val) (room : count.val * size.val ≤ out.val.length) :
    ∃ out', write.mark_pages_used out count size = ok out' ∧ out'.val.length = out.val.length ∧
      ∀ p, bytes out' p = marked count.val size.val p (bytes out p) := by
  have eight : (8#usize : Std.Usize).val = 8 := rfl
  obtain ⟨span,rs,ws,vs⟩ := Straight.timesSize size 8#usize (by rw [eight]; exact word)
  rw [eight] at vs
  obtain ⟨hi,rh,vh⟩ := Straight.result (UScalar.div_ceil.spec_bounds count span (by omega))
  obtain ⟨o,go,len,are⟩ := intervals count size span vs wide file hi (fun i h => by
    have := Nat.mul_le_mul_right span.val (show i + 1 ≤ hi.val from h)
    have e : (i + 1) * span.val = 8 * size.val * i + span.val := by rw [vs]; ring
    omega) _ 0#usize out rfl room
  refine ⟨o,by simp only [write.mark_pages_used,rs,ws,lift,bind_ok,bind_tc_ok,core.num.Usize.div_ceil,rh]; exact go,len,fun p => ?_⟩
  rw [are]
  by_cases h : p / size.val / size.val < hi.val
  · rw [ite_eq_left ⟨Nat.zero_le _,h⟩]
  · rw [ite_eq_right (fun k => h k.2)]
    have far := Nat.mul_le_mul_right span.val (show hi.val ≤ p / size.val / size.val by omega)
    have e : p / size.val / size.val * span.val = 8 * size.val * (p / size.val / size.val) := by rw [vs]; ring
    have none_ : used count.val size.val (p / size.val / size.val) (p % size.val) = 0 := by unfold used; omega
    unfold marked
    rw [none_,clear_none,ite_self]

#print axioms marks_exact

end PageMaps
