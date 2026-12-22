import Straight
import ElfLoongarch
import Aeneas.Std.IteratorTrace

/-! LoongArch page deltas and header flags. -/
open Aeneas Aeneas.Std Result bald_elf_loongarch
namespace LoongPage

private theorem page_toNat (x : BitVec 64) : (x &&& ~~~0xfff#64).toNat = x.toNat / 4096 * 4096 := by
  have : x &&& ~~~0xfff#64 = (x >>> 12) <<< 12 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    interval_cases k <;> simp
  rw [this]
  simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

/-- What `pcalau12i` at `pc` computes from its immediate. -/
def pageOf (pc : BitVec 64) (hi : BitVec 32) : BitVec 64 := (pc &&& ~~~0xfff#64) + (hi <<< 12).signExtend 64
/-- The sign-extended low part of an address. -/
def lowPart (x : BitVec 64) : BitVec 64 := (x.setWidth 12).signExtend 64

private theorem carry (t : BitVec 64) : ((t + 0x800#64) &&& ~~~0xfff#64) + lowPart t = t := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,page_toNat,lowPart,BitVec.toNat_signExtend,BitVec.msb_eq_decide]
  simp only [BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_ofNat,decide_eq_true_eq]
  have := t.isLt
  split <;> omega

private theorem fold32 (x : BitVec 64) (lo : -2^31 ≤ x.toInt) (hi : x.toInt < 2^31) :
    (x.setWidth 32).signExtend 64 = x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega),← BitVec.signExtend_eq_setWidth_of_le _ (by omega),
    BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ (by omega)]
  apply Int.bmod_eq_of_le <;> omega

theorem hi20_reaches (target pc : Std.U64) :
    ∃ hi, hi20 target pc = ok hi ∧ hi.val < 2^20 ∧
      (pageOf pc.bv hi.bv + lowPart target.bv).setWidth 32 = target.bv.setWidth 32 ∧
      (-2^31 ≤ (target.bv - lowPart target.bv - (pc.bv &&& ~~~0xfff#64)).toInt →
        (target.bv - lowPart target.bv - (pc.bv &&& ~~~0xfff#64)).toInt < 2^31 →
        pageOf pc.bv hi.bv + lowPart target.bv = target.bv) := by
  refine ⟨_,by straight [hi20,page],?_⟩
  have whole := carry target.bv
  change (_ : BitVec 32).toNat < _ ∧ _
  simp only [Straight.bvCast,Straight.bvAnd]
  change (BitVec.setWidth 32 ((((target.bv + 0x800#64) &&& ~~~0xfff#64) - (pc.bv &&& ~~~0xfff#64)) >>> 12
      &&& 0xfffff#64)).toNat < 2^20 ∧ (pageOf pc.bv (BitVec.setWidth 32 ((((target.bv + 0x800#64) &&& ~~~0xfff#64) -
        (pc.bv &&& ~~~0xfff#64)) >>> 12 &&& 0xfffff#64)) + _).setWidth 32 = _ ∧ (_ → _ → pageOf pc.bv
        (BitVec.setWidth 32 ((((target.bv + 0x800#64) &&& ~~~0xfff#64) -
        (pc.bv &&& ~~~0xfff#64)) >>> 12 &&& 0xfffff#64)) + _ = _)
  have a := page_toNat (target.bv + 0x800#64)
  have b := page_toNat pc.bv
  unfold pageOf
  generalize (target.bv + 0x800#64) &&& ~~~0xfff#64 = t at *
  generalize pc.bv &&& ~~~0xfff#64 = p at *
  have aligned : (t - p).toNat % 4096 = 0 := by
    rw [BitVec.toNat_sub]
    have := t.isLt
    have := p.isLt
    omega
  have sum : p + (t - p) + lowPart target.bv = target.bv := by
    rw [BitVec.add_comm p,BitVec.sub_add_cancel,whole]
  have delta : target.bv - lowPart target.bv - p = t - p := by
    rw [← BitVec.eq_sub_iff_add_eq.mpr whole]
  rw [delta]
  generalize t - p = d at *
  have field : d >>> 12 &&& 0xfffff#64 = ((d >>> 12).setWidth 20).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    interval_cases k <;> simp
  rw [field]
  have back : BitVec.setWidth 32 (((d >>> 12).setWidth 20).setWidth 64) <<< 12 = d.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    omega
  rw [back]
  refine ⟨?_,?_,fun lo hi => ?_⟩
  · simp only [BitVec.toNat_setWidth]
    omega
  · have narrow : ((d.setWidth 32).signExtend 64).setWidth 32 = d.setWidth 32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      interval_cases k <;> simp [BitVec.getElem_signExtend]
    rw [BitVec.setWidth_add _ _ (by omega),BitVec.setWidth_add _ _ (by omega),narrow,
      ← BitVec.setWidth_add _ _ (by omega),← BitVec.setWidth_add _ _ (by omega),sum]
  · rw [fold32 d lo hi,sum]

/-- The floating-point ABI of an object's header flags, zero when unrecorded. -/
def abiOf (w : BitVec 32) : BitVec 32 := w &&& 7#32
def Agree (x y : BitVec 32) : Prop := abiOf x = 0#32 ∨ abiOf y = 0#32 ∨ abiOf x = abiOf y
/-- Only an ABI and object-file version 0 or 1 are recorded, and recorded ABIs agree. -/
def Mergeable (xs : List Std.U32) : Prop :=
  (∀ x ∈ xs, x.bv &&& ~~~0x47#32 = 0#32) ∧ ∀ x ∈ xs, ∀ y ∈ xs, Agree x.bv y.bv
def union (xs : List Std.U32) : BitVec 32 := xs.foldr (fun x rest => x.bv ||| rest) 0#32

private theorem version (x : BitVec 32) (h : x &&& ~~~192#32 = 0#32) :
    x = 0#32 ∨ x = 64#32 ∨ x = 128#32 ∨ x = 192#32 := by
  have e : x = ((x >>> 6).setWidth 2).setWidth 32 <<< 6 ||| (x &&& ~~~192#32) := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    interval_cases k <;> simp
  rw [h] at e
  generalize (x >>> 6).setWidth 2 = y at e
  have all : ∀ y : BitVec 2, y.setWidth 32 <<< 6 ||| 0#32 = 0#32 ∨ y.setWidth 32 <<< 6 ||| 0#32 = 64#32 ∨
      y.setWidth 32 <<< 6 ||| 0#32 = 128#32 ∨ y.setWidth 32 <<< 6 ||| 0#32 = 192#32 := by decide
  rw [e]
  exact all y

private theorem newest (a b : Std.U32) (ha : a.bv &&& ~~~192#32 = 0#32) (hb : b.bv &&& ~~~192#32 = 0#32) :
    (core.cmp.impls.OrdU32.max a b).bv &&& ~~~192#32 = 0#32 ∧
    ((core.cmp.impls.OrdU32.max a b).bv &&& 128#32 = 0#32 ↔ a.bv &&& 128#32 = 0#32 ∧ b.bv &&& 128#32 = 0#32) ∧
    (a.bv &&& 128#32 = 0#32 → b.bv &&& 128#32 = 0#32 →
      (core.cmp.impls.OrdU32.max a b).bv = a.bv ||| b.bv) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  rcases version a ha with rfl|rfl|rfl|rfl <;> rcases version b hb with rfl|rfl|rfl|rfl <;> decide

/-- The merge from an accumulated ABI and version. -/
private def Good (abi obj : BitVec 32) (xs : List Std.U32) : Prop :=
  obj &&& 128#32 = 0#32 ∧ (∀ x ∈ xs, Agree abi x.bv) ∧ Mergeable xs

private theorem agree_comm {x y : BitVec 32} (h : Agree x y) : Agree y x := by
  rcases h with h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr h.symm)

private theorem agree_self (x : BitVec 32) : Agree x x := .inr (.inr rfl)

private theorem abi_abi (x : BitVec 32) : abiOf (abiOf x) = abiOf x := by
  simp [abiOf,BitVec.and_assoc]

/-- One accepted object leaves the condition on the remaining ones unchanged. -/
private theorem step_good (abi obj obj' : BitVec 32) (f : Std.U32) (xs : List Std.U32)
    (fits : Agree abi f.bv) (known : f.bv &&& ~~~199#32 = 0#32)
    (new : obj' &&& 128#32 = 0#32 ↔ obj &&& 128#32 = 0#32 ∧ (f.bv &&& 192#32) &&& 128#32 = 0#32)
    (abi' : BitVec 32) (next : abi' = if abiOf f.bv = 0#32 then abi else abiOf f.bv) :
    Good abi' obj' xs ↔ Good abi obj (f :: xs) := by
  have clean : f.bv &&& ~~~0x47#32 = 0#32 ↔ (f.bv &&& 192#32) &&& 128#32 = 0#32 := by
    have : f.bv &&& ~~~0x47#32 = (f.bv &&& ~~~199#32) ||| ((f.bv &&& 192#32) &&& 128#32) := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      interval_cases k <;> simp
    rw [this,known,BitVec.zero_or]
  have both : ∀ x : Std.U32, Agree abi' x.bv ↔ Agree abi x.bv ∧ Agree f.bv x.bv := by
    intro x
    rw [next]
    split
    · rename_i none
      exact ⟨fun h => ⟨h,.inl none⟩,And.left⟩
    · rename_i some
      constructor
      · intro h
        rw [Agree,abi_abi] at h
        refine ⟨?_,h⟩
        rcases fits with g|g|g
        · exact .inl g
        · exact absurd g some
        · rw [Agree,g]
          exact h
      · rintro ⟨_,h⟩
        rw [Agree,abi_abi]
        exact h
  simp only [Good,Mergeable,List.forall_mem_cons,new,both,clean]
  constructor
  · rintro ⟨⟨a,b⟩,c,d,e⟩
    exact ⟨a,⟨fits,fun x hx => (c x hx).1⟩,⟨b,d⟩,⟨agree_self _,fun x hx => (c x hx).2⟩,
      fun x hx => ⟨agree_comm (c x hx).2,e x hx⟩⟩
  · rintro ⟨a,⟨_,c⟩,⟨b,d⟩,⟨_,e⟩,g⟩
    exact ⟨⟨a,b⟩,fun x hx => ⟨c x hx,e x hx⟩,d,fun x hx => (g x hx).2⟩

private theorem step_union (abi obj f rest abi' obj' : BitVec 32) (fits : Agree abi f) (small : abiOf abi = abi)
    (known : f &&& ~~~199#32 = 0#32) (next : abi' = if abiOf f = 0#32 then abi else abiOf f)
    (new : obj' = obj ||| (f &&& 192#32)) :
    abi' ||| obj' ||| rest = abi ||| obj ||| (f ||| rest) := by
  have parts : f = abiOf f ||| (f &&& 192#32) := by
    have : f = (f &&& ~~~199#32) ||| (abiOf f ||| (f &&& 192#32)) := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      unfold abiOf
      interval_cases k <;> simp
    rw [known,BitVec.zero_or] at this
    exact this
  have joined : abi' = abi ||| abiOf f := by
    rw [next]
    split
    · rename_i none
      rw [none,BitVec.or_zero]
    · rename_i some
      rcases fits with g|g|g
      · rw [← small,g,BitVec.zero_or]
      · exact absurd g some
      · rw [← small,g,BitVec.or_self]
  rw [joined,new]
  conv => rhs; rw [parts]
  generalize abiOf f = a
  generalize f &&& 192#32 = b
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_or]
  cases abi.getLsbD k <;> cases a.getLsbD k <;> cases obj.getLsbD k <;> cases b.getLsbD k <;> rfl

private theorem at_end {T I : Type} (into : core.iter.traits.collect.IntoIterator T Std.U32 I) {i t : I}
    (stop : into.iteratorInst.next i = ok (none,t)) (abi obj : Std.U32) :
    ∃ r, merge_eflags_loop.body into i abi obj = ok (.done r) ∧
      ((∃ e, r = .Err e ∧ 64#u32 < obj) ∨ (r = .Ok (abi ||| obj) ∧ ¬ 64#u32 < obj)) := by
  simp only [merge_eflags_loop.body,stop,uncurry,bind_ok,EF_LOONGARCH_OBJABI_V1,lift]
  split
  · rename_i new
    exact ⟨_,rfl,.inl ⟨_,rfl,new⟩⟩
  · rename_i old
    exact ⟨_,rfl,.inr ⟨rfl,old⟩⟩

private theorem at_object {T I : Type} (into : core.iter.traits.collect.IntoIterator T Std.U32 I) {i t : I}
    {f : Std.U32} (step : into.iteratorInst.next i = ok (some f,t)) (abi obj : Std.U32)
    (small : abiOf abi.bv = abi.bv) :
    (∃ abi', merge_eflags_loop.body into i abi obj =
        ok (.cont (t,abi',core.cmp.impls.OrdU32.max obj (f &&& 192#u32))) ∧
      Agree abi.bv f.bv ∧ f.bv &&& ~~~199#32 = 0#32 ∧
      abi'.bv = if abiOf f.bv = 0#32 then abi.bv else abiOf f.bv) ∨
    (∃ e, merge_eflags_loop.body into i abi obj = ok (.done (.Err e)) ∧
      ¬ (Agree abi.bv f.bv ∧ f.bv &&& ~~~199#32 = 0#32)) := by
  have none : (f &&& 7#u32 != 0#u32) = true ↔ ¬ abiOf f.bv = 0#32 := by
    rw [bne_iff_ne,ne_eq,UScalar.eq_equiv_bv_eq]
    rfl
  have empty : (abi != 0#u32) = true ↔ ¬ abiOf abi.bv = 0#32 := by
    rw [bne_iff_ne,ne_eq,UScalar.eq_equiv_bv_eq,small]
    rfl
  have other : (abi != f &&& 7#u32) = true ↔ ¬ abiOf abi.bv = abiOf f.bv := by
    rw [bne_iff_ne,ne_eq,UScalar.eq_equiv_bv_eq,small]
    rfl
  have unknown : (f &&& ~~~(7#u32 ||| 192#u32) != 0#u32) = true ↔ ¬ f.bv &&& ~~~199#32 = 0#32 := by
    rw [bne_iff_ne,ne_eq,UScalar.eq_equiv_bv_eq]
    rfl
  generalize run : merge_eflags_loop.body into i abi obj = r
  have seven : EF_LOONGARCH_ABI_MODIFIER_MASK = 7#u32 := by rw [EF_LOONGARCH_ABI_MODIFIER_MASK]
  have versions : EF_LOONGARCH_OBJABI_MASK = 192#u32 := by rw [EF_LOONGARCH_OBJABI_MASK]
  rw [merge_eflags_loop.body,step,bind_ok] at run
  simp only [uncurry,lift,bind_ok,seven,versions] at run
  split at run
  · rename_i a
    have a := none.mp a
    split at run
    · split at run
      · rename_i b c
        refine .inr ⟨_,run.symm,fun h => ?_⟩
        rcases h.1 with h|h|h
        · exact empty.mp b h
        · exact a h
        · exact other.mp c h
      · rename_i c
        have same : abiOf abi.bv = abiOf f.bv := by_contra fun h => c (other.mpr h)
        split at run
        · rename_i d
          exact .inr ⟨_,run.symm,fun h => unknown.mp d h.2⟩
        · rename_i d
          exact .inl ⟨_,run.symm,.inr (.inr same),by_contra fun h => d (unknown.mpr h),by rw [ite_eq_right a]; rfl⟩
    · rename_i b
      have clear : abiOf abi.bv = 0#32 := by_contra fun h => b (empty.mpr h)
      split at run
      · rename_i d
        exact .inr ⟨_,run.symm,fun h => unknown.mp d h.2⟩
      · rename_i d
        exact .inl ⟨_,run.symm,.inl clear,by_contra fun h => d (unknown.mpr h),by rw [ite_eq_right a]; rfl⟩
  · rename_i a
    have a : abiOf f.bv = 0#32 := by_contra fun h => a (none.mpr h)
    split at run
    · rename_i d
      exact .inr ⟨_,run.symm,fun h => unknown.mp d h.2⟩
    · rename_i d
      exact .inl ⟨_,run.symm,.inr (.inl a),by_contra fun h => d (unknown.mpr h),by rw [ite_eq_left a]⟩

private theorem known_of_clean (x : BitVec 32) (h : x &&& ~~~0x47#32 = 0#32) : x &&& ~~~199#32 = 0#32 := by
  have : x &&& ~~~199#32 = (x &&& ~~~0x47#32) &&& ~~~199#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    interval_cases k <;> simp
  rw [this,h,BitVec.zero_and]

private theorem only_version (x : BitVec 32) : x &&& 192#32 &&& ~~~192#32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  interval_cases k <;> simp

private theorem merge_loop {T I : Type} (into : core.iter.traits.collect.IntoIterator T Std.U32 I) {i : I}
    {xs : List Std.U32} (run : into.iteratorInst.Yields i xs) :
    ∀ abi obj : Std.U32, abiOf abi.bv = abi.bv → obj.bv &&& ~~~192#32 = 0#32 →
      ∃ r, merge_eflags_loop into i abi obj = ok r ∧
        match r with
        | .Ok v => Good abi.bv obj.bv xs ∧ v.bv = abi.bv ||| obj.bv ||| union xs
        | .Err _ => ¬ Good abi.bv obj.bv xs := by
  induction run with
  | nil stop =>
    intro abi obj ha ho
    have limit : 64#u32 < obj ↔ ¬ obj.bv &&& 128#32 = 0#32 := by
      obtain ⟨obj⟩ := obj
      rcases version obj ho with rfl|rfl|rfl|rfl <;> decide
    obtain ⟨r,done,spec⟩ := at_end into stop abi obj
    refine ⟨r,by rw [merge_eflags_loop,loop.eq_def]; simp only [done,bind_ok],?_⟩
    rcases spec with ⟨e,rfl,new⟩|⟨rfl,old⟩
    · intro good
      exact limit.mp new good.1
    · refine ⟨⟨by_contra fun h => old (limit.mpr h),by simp,by simp [Mergeable]⟩,?_⟩
      rw [union,List.foldr_nil,BitVec.or_zero]
      rfl
  | @cons s t f xs step rest ih =>
    intro abi obj ha ho
    rcases at_object into step abi obj ha with ⟨abi',turn,fits,known,eq⟩|⟨e,done,bad⟩
    · have part := only_version f.bv
      obtain ⟨mask,flag,sum⟩ := newest obj (f &&& 192#u32) ho part
      have small : abiOf abi'.bv = abi'.bv := by
        rw [eq]
        split
        · exact ha
        · exact abi_abi _
      obtain ⟨r,run,spec⟩ := ih abi' _ small mask
      have good := step_good abi.bv obj.bv _ f xs fits known flag abi'.bv eq
      refine ⟨r,?_,?_⟩
      · rw [merge_eflags_loop,loop.eq_def]
        simp only [turn,bind_ok]
        exact run
      cases r with
      | Err e => exact fun h => spec (good.mpr h)
      | Ok v =>
        have ⟨held,value⟩ := spec
        have bits := flag.mp held.1
        refine ⟨good.mp held,?_⟩
        rw [value]
        exact step_union abi.bv obj.bv f.bv _ _ _ fits ha known eq (sum bits.1 bits.2)
    · refine ⟨.Err e,by rw [merge_eflags_loop,loop.eq_def]; simp only [done,bind_ok],fun good => bad ⟨?_,?_⟩⟩
      · exact good.2.1 f (by simp)
      · exact known_of_clean f.bv (good.2.2.1 f (by simp))

/-- The merge accepts exactly the mergeable inputs, whatever their number
and order, and keeps every recorded bit. -/
theorem merge_eflags_consensus {T I : Type} (into : core.iter.traits.collect.IntoIterator T Std.U32 I) (flags : T)
    {i : I} {xs : List Std.U32} (start : into.into_iter flags = ok i) (run : into.iteratorInst.Yields i xs) :
    ∃ r, merge_eflags into flags = ok r ∧
      match r with
      | .Ok v => Mergeable xs ∧ v.bv = union xs
      | .Err _ => ¬ Mergeable xs := by
  obtain ⟨r,done,spec⟩ := merge_loop into run 0#u32 0#u32 (by decide) (by decide)
  refine ⟨r,by rw [merge_eflags,start,bind_ok]; exact done,?_⟩
  have good : Good (0#u32 : Std.U32).bv (0#u32 : Std.U32).bv xs ↔ Mergeable xs :=
    ⟨fun h => h.2.2,fun h => ⟨by decide,fun x _ => .inl (by decide),h⟩⟩
  cases r with
  | Ok v => exact ⟨good.mp spec.1,by rw [spec.2]; exact BitVec.zero_or ..⟩
  | Err e => exact fun h => spec (good.mpr h)

#print axioms hi20_reaches
#print axioms merge_eflags_consensus

end LoongPage
