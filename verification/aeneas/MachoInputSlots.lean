import MachoInputSections
import MachoLinkBaldSlots

/-! Relocations for pointers of the indirect symbol table. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun ControlFlow
open Stub (field unsigned)
open bald_macho_types (RelocationInfo)
namespace MachoInput
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-! ## The places that have a relocation -/

/-- Before `n` the predicate holds, and from there on it doesn't. -/
private theorem parts {l : List Std.I32} (p : Std.I32 → Bool) (down : ∀ a b : Std.I32, a.val ≤ b.val → p b = true → p a = true)
    (sorted : l.Pairwise fun a b => a.val ≤ b.val) (j : Nat) (h : j < l.length) : p l[j] = true ↔ j < l.findIdx fun b => !p b := by
  constructor
  · intro x
    by_contra c
    have small : (l.findIdx fun b => !p b) < l.length := by omega
    have := List.findIdx_getElem (w := small)
    have le : l[l.findIdx fun b => !p b].val ≤ l[j].val := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt c) with more | more
      · exact List.pairwise_iff_getElem.mp sorted _ _ small h more
      · simp [more]
    rw [down _ _ le x] at this
    cases this
  · intro x
    have := List.not_of_lt_findIdx x
    simpa using this

theorem search_ok {v : Slice Std.I32} {x : Std.I32} (sorted : v.val.Pairwise fun a b => a.val ≤ b.val) {r b} (run : core.slice.Slice.binary_search core.cmp.OrdI32 v x = ok r)
    (test : core.result.Result.is_ok r = ok b) : b = decide (x ∈ v.val) := by
  let lo := v.val.findIdx fun b => !decide (b.val < x.val)
  let hi := v.val.findIdx fun b => !decide (b.val ≤ x.val)
  have low := parts (fun b => decide (b.val < x.val)) (fun a b le h => by simp at h ⊢; omega) sorted
  have high := parts (fun b => decide (b.val ≤ x.val)) (fun a b le h => by simp at h ⊢; omega) sorted
  have at_ (i : Nat) (h : i < v.val.length) : (core.slice.Slice.binary_search.compare core.cmp.OrdI32).call_mut x v.val[i] = ok (compare v.val[i].val x.val,x) := by
    simp [core.slice.Slice.binary_search.compare,core.cmp.OrdI32,core.cmp.impls.OrdI32.cmp]
  have within : hi ≤ v.val.length := List.findIdx_le_length
  have le : lo ≤ hi := by
    by_contra c
    have small : hi < v.val.length := Nat.lt_of_lt_of_le (Nat.lt_of_not_le c) List.findIdx_le_length
    have a := (low hi small).mpr (Nat.lt_of_not_le c)
    have b := mt (high hi small).mp (Nat.lt_irrefl _)
    simp only [decide_eq_true_eq] at a b
    omega
  have order : core.slice.Slice.binary_search_by.ordered (core.slice.Slice.binary_search.compare core.cmp.OrdI32) v x lo hi := by
    intro j h
    rw [at_ j h]
    congr 2
    have a := low j h
    have b := high j h
    simp only [decide_eq_true_eq] at a b
    split
    · rename_i c; exact Int.compare_eq_lt.mpr (a.mpr c)
    · rename_i c
      split
      · rename_i d; exact Int.compare_eq_eq.mpr (by have := b.mpr d; have := mt a.mp c; omega)
      · rename_i d; exact Int.compare_eq_gt.mpr (by have := mt b.mp d; omega)
  unfold core.slice.Slice.binary_search at run
  rw [core.slice.Slice.binary_search_by.eq _ v x lo hi le within order] at run
  cases same run
  unfold core.slice.Slice.binary_search_by.answer at test
  split at test
  · rename_i c
    have : b = true := by simpa [core.result.Result.is_ok,eq_comm] using test
    subst this
    refine (decide_eq_true ?_).symm
    have inside : lo < v.val.length := by omega
    have a := mt (low lo inside).mp (Nat.lt_irrefl _)
    have b := (high lo inside).mpr c
    simp only [decide_eq_true_eq] at a b
    have : v.val[lo] = x := IScalar.eq_of_val_eq (by omega)
    exact this ▸ List.getElem_mem inside
  · rename_i c
    have : b = false := by simpa [core.result.Result.is_ok,eq_comm] using test
    subst this
    refine (decide_eq_false fun mem => ?_).symm
    obtain ⟨j,h,e⟩ := List.mem_iff_getElem.mp mem
    have a := low j h
    have b := high j h
    rw [e] at a b
    simp only [decide_eq_true_eq] at a b
    omega

theorem sorted_ok {s t : Slice Std.I32} (h : core.slice.Slice.sort_unstable core.cmp.OrdI32 s = ok t) :
    t.val.Perm s.val ∧ t.val.Pairwise fun a b => a.val ≤ b.val := by
  obtain ⟨out,run,perm,order⟩ := Straight.result (core.slice.Slice.sort_unstable.spec core.cmp.OrdI32 s (fun a b => decide (a.val < b.val)) ⟨
    fun a b => by simp [core.cmp.OrdI32,core.cmp.PartialOrdI32,liftFun2,core.cmp.impls.PartialOrdI32.lt],fun a b h => by simp at h ⊢; omega,fun a b c h g => by simp at h g ⊢; omega⟩)
  cases same (run.symm.trans h)
  exact ⟨perm,order.imp fun h => by simpa using h⟩

/-! ## One slot -/

private theorem saturated (a b : Std.U64) : (core.num.U64.saturating_add a b).val = min (a.val + b.val) (2^64-1) := by
  have most : UScalar.max .U64 = 2^64-1 := by rw [UScalar.max]; rfl
  change (BitVec.ofNat 64 (min (UScalar.max .U64) (a.val + b.val))).toNat = _
  rw [most,BitVec.toNat_ofNat,Nat.min_comm]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by omega))

open bald_macho_indirect_slots (Object listed_symbol slot_target slot_relocation)

private theorem bit_of {e m : Std.U32} {i : Nat} (hm : m.val = 2^i) : (e &&& m) = 0#u32 ↔ e.val.testBit i = false := by
  have v : (e &&& m).val = e.val &&& 2^i := by rw [UScalar.val_and,hm]
  constructor
  · intro h
    rw [h,Nat.and_two_pow] at v
    cases t : e.val.testBit i with
    | false => rfl
    | true =>
      rw [t] at v
      have := Nat.two_pow_pos i
      simp at v
  · intro h
    apply UScalar.eq_of_val_eq
    rw [v,Nat.and_two_pow,h]; simp

private theorem bits_of {e : Std.U32} : (e &&& (bald_macho_indirect_slots.INDIRECT_SYMBOL_LOCAL ||| bald_macho_indirect_slots.INDIRECT_SYMBOL_ABS)) = 0#u32 ↔
    e.val.testBit 31 = false ∧ e.val.testBit 30 = false := by
  have v : (e &&& (bald_macho_indirect_slots.INDIRECT_SYMBOL_LOCAL ||| bald_macho_indirect_slots.INDIRECT_SYMBOL_ABS)).val =
      (e.val &&& 2^31) ||| (e.val &&& 2^30) := by
    rw [UScalar.val_and,UScalar.val_or,Nat.and_or_distrib_left]
    simp [bald_macho_indirect_slots.INDIRECT_SYMBOL_LOCAL,bald_macho_indirect_slots.INDIRECT_SYMBOL_ABS]
  constructor
  · intro h
    rw [h] at v
    obtain ⟨a,b⟩ := Nat.or_eq_zero_iff.mp v.symm
    rw [Nat.and_two_pow] at a b
    constructor
    · cases t : e.val.testBit 31 with
      | false => rfl
      | true => rw [t] at a; simp at a
    · cases t : e.val.testBit 30 with
      | false => rfl
      | true => rw [t] at b; simp at b
  · rintro ⟨a,b⟩
    apply UScalar.eq_of_val_eq
    rw [v,Nat.and_two_pow,Nat.and_two_pow,a,b]; simp

private theorem context_ok {α C F : Type} {inst inst2} {o : Option α} {f : F} {c : C} {x : α}
    (h : core.option.Option.Insts.AnyhowContextTNever.with_context (C := C) inst inst2 o f = ok (core.result.Result.Ok x) ∨
      core.option.Option.Insts.AnyhowContextTNever.context (C := C) inst o c = ok (core.result.Result.Ok x)) : o = some x := by
  rcases h with h | h
  · cases o <;> simp [core.option.Option.Insts.AnyhowContextTNever.with_context] at h; rw [h]
  · cases o <;> simp [core.option.Option.Insts.AnyhowContextTNever.context] at h; rw [h]

theorem listed_ok (pods : Pods σ) {o : Object} {s : bald_macho_indirect_slots.Section} {slot : Std.Usize} {e : Std.U32}
    (_table : o.indirect.1.val + 4*o.indirect.2.val ≤ o.data.val.length)
    (h : listed_symbol (σ := σ) o s slot = ok (.Ok e)) : s.reserved1.val + slot.val < o.indirect.2.val ∧ e.val = num o.data.val (o.indirect.1.val + 4*(s.reserved1.val+slot.val)) 4 := by
  unfold listed_symbol at h
  peel h with i wide
  obtain rfl := same wide
  peel h with a sum
  peel h with r known
  pass h with n is
  subst is
  have sum : n.val = s.reserved1.val + slot.val := by
    have : a = some n := by
      cases a <;> simp [core.option.Option.Insts.AnyhowContextTNever.context] at known
      rw [known]
    subst this
    rw [added sum,widened]
  peel h with i1 wide
  obtain rfl := same wide
  split at h
  · peel h with e1 message
    cases same h
  · rename_i less
    have less : n.val < o.indirect.2.val := by
      have : ¬ (UScalar.cast .Usize o.indirect.2 : Std.Usize).val ≤ n.val := by simpa using less
      rw [widened] at this; omega
    peel h with i2 wide
    obtain rfl := same wide
    peel h with i3 times
    have cap := o.data.property
    have times : i3.val = n.val * 4 := by
      have : i3.val = n.val * (4#usize : Std.Usize).val := by
        first
        | exact ParseRun.times times
        | exact ParseRun.scaled times (Nat.le_trans (by simp; omega) cap)
      simpa using this
    peel h with p sum1
    have sum1 : p.val = (UScalar.cast .Usize o.indirect.1 : Std.Usize).val + i3.val := by
      have := widened o.indirect.1
      sum sum1 under o.data.len
    rw [widened] at sum1
    obtain ⟨_,is⟩ := read_ok pods.word h
    rw [num_part _ _ _ _ _ (by decide)] at is
    exact ⟨by omega,by rw [is]; congr 1; omega⟩

/-- The relocation that Bald makes for a slot, as it is stored. -/
def Encodes (i : Std.U32) (number : Nat) (external : Bool) : Prop := i.val % 2^24 = number ∧ i.val/2^24 % 2 = 0 ∧ i.val/2^25 % 4 = 3 ∧ (i.val/2^27 % 2 == 1) = external ∧ i.val/2^28 = 0

private theorem encoded {i : Std.U32} {a n : Nat} (h : i.val = 2^24*a + n) (small : n < 2^24) : i.val % 2^24 = n ∧ i.val/2^24 = a := by omega

private theorem length_is {i : Std.U32} : (3#u32 <<< 25#i32 = ok i ∨ lift (Std.U32.wrapping_shl 3#u32 (IScalar.hcast .U32 25#i32)) = ok i) → i.val = 2^24*6 := by
  rintro (h | h)
  · rw [Straight.shl _ _ (by decide)] at h
    cases same h; rfl
  · cases same h; decide

private theorem external_is {i : Std.U32} : (1#u32 <<< 27#i32 = ok i ∨ lift (Std.U32.wrapping_shl 1#u32 (IScalar.hcast .U32 27#i32)) = ok i) → i.val = 2^24*8 := by
  rintro (h | h)
  · rw [Straight.shl _ _ (by decide)] at h
    cases same h; rfl
  · cases same h; decide

theorem target_ok (pods : Pods σ) {o : Object} {e : Std.U32} {p : Std.Usize} {r} (wide : o.is32 = false) (h : slot_target (σ := σ) o e p = ok (.Ok r)) :
    (e.val.testBit 30 = true ∧ r = none) ∨
    (e.val.testBit 30 = false ∧ e.val.testBit 31 = false ∧ e.val < o.symbol_count.val ∧ ∃ i, r = some i ∧ Encodes i e.val true) ∨
    (e.val.testBit 30 = false ∧ e.val.testBit 31 = true ∧ p.val + 8 ≤ o.data.val.length ∧ ∃ i k, r = some i ∧ Encodes i (k+1) false ∧
      o.ranges.val.findIdx? (fun x => decide (x.1.val ≤ num o.data.val p.val 8 ∧ num o.data.val p.val 8 < x.1.val+x.2.val)) = some k) := by
  have abs : (e &&& bald_macho_indirect_slots.INDIRECT_SYMBOL_ABS) = 0#u32 ↔ e.val.testBit 30 = false :=
    bit_of (by simp [bald_macho_indirect_slots.INDIRECT_SYMBOL_ABS])
  have loc : (e &&& bald_macho_indirect_slots.INDIRECT_SYMBOL_LOCAL) = 0#u32 ↔ e.val.testBit 31 = false :=
    bit_of (by simp [bald_macho_indirect_slots.INDIRECT_SYMBOL_LOCAL])
  unfold slot_target at h
  simp only [wide,Bool.false_eq_true,ite_false] at h
  peel h with three is
  obtain rfl := same is
  peel h with i masked
  obtain rfl := same masked
  split at h
  · rename_i some_
    cases same h
    have : ¬ e.val.testBit 30 = false := fun x => by simp [abs.mpr x] at some_
    exact .inl ⟨by simpa using this,rfl⟩
  rename_i none_
  have none_ : e.val.testBit 30 = false := abs.mp (UScalar.eq_of_val_eq (by simpa using none_))
  peel h with i1 masked1
  obtain rfl := same masked1
  split at h
  · rename_i zero
    have zero := loc.mp zero
    peel h with i2 wide1
    obtain rfl := same wide1
    split at h
    · peel h with a b
      peel h with a1 b1
      cases same h
    rename_i few
    have few : e.val < o.symbol_count.val := by
      have : ¬ o.symbol_count.val ≤ (UScalar.cast .Usize e : Std.Usize).val := by simpa using few
      rw [widened] at this; omega
    split at h
    · peel h with a b
      peel h with a1 b1
      cases same h
    rename_i small
    have small : e.val < 2^24 := by
      have : ¬ (16777215#u32 : Std.U32).val < e.val := by simpa using small
      simp at this; omega
    peel h with i3 a
    have a := length_is (by first | exact .inl a | exact .inr a)
    peel h with i4 b
    have b := external_is (by first | exact .inl b | exact .inr b)
    peel h with i5 c
    obtain rfl := same c
    peel h with i6 d
    obtain rfl := same d
    cases same h
    have v : ((i3 ||| i4) ||| e).val = 2^24*14 + e.val := by
      rw [UScalar.val_or,UScalar.val_or,a,b,Nat.two_pow_add_eq_or_of_lt small]; rfl
    obtain ⟨x,y⟩ := encoded v small
    exact .inr (.inl ⟨none_,zero,few,_,rfl,x,by omega,by omega,beq_iff_eq.mpr (by omega),by omega⟩)
  · rename_i local_
    have local_ : e.val.testBit 31 = true := by
      cases t : e.val.testBit 31 with
      | false => exact absurd (loc.mpr t) local_
      | true => rfl
    peel h with r1 read
    pass h with value is
    subst is
    obtain ⟨room,value_⟩ := read_ok pods.wide read
    rw [num_part _ _ _ _ _ (by decide),Nat.add_zero] at value_
    peel h with it start
    cases same start
    rw [core.slice.iter.IteratorSliceIter.position_eq _ value (fun x => decide (x.1.val ≤ value.val ∧ value.val < min (x.1.val+x.2.val) (2^64-1))) (fun x => by
      obtain ⟨start,size⟩ := x
      have total : (core.num.U64.saturating_add start size).val = min (start.val+size.val) (2^64-1) := saturated _ _
      show slot_target.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairU64U64Bool.call_mut value (start,size) = _
      unfold slot_target.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairU64U64Bool.call_mut
      show (if value ≥ start then do
          let i ← lift (core.num.U64.saturating_add start size)
          ok (decide (value < i),value) else ok (false,value)) = _
      by_cases le : start.val ≤ value.val
      · rw [ite_eq_left (show value ≥ start from le)]
        simp only [lift,Std.bind_ok,ok.injEq,Prod.mk.injEq,and_true]
        rw [decide_eq_decide]
        show value.val < (core.num.U64.saturating_add start size).val ↔ _
        rw [total]; exact ⟨fun h => ⟨le,h⟩,fun h => h.2⟩
      · rw [ite_eq_right (show ¬ value ≥ start from le)]
        simp [le])] at h
    peel h with y found
    obtain ⟨o1,it⟩ := y
    peel h with r2 some_
    pass h with k is
    subst is
    have some_ : o1 = some k := by
      cases o1 <;> simp [core.option.Option.Insts.AnyhowContextTNever.with_context] at some_
      rw [some_]
    subst some_
    split at h
    · peel h with a b
      cases same h
    rename_i small
    have small : k.val < 2^24-1 := by
      have : ¬ (16777215#usize : Std.Usize).val ≤ k.val := by simpa using small
      simp at this; omega
    peel h with i3 a
    have a := length_is (by first | exact .inl a | exact .inr a)
    peel h with i4 b
    obtain rfl := same b
    have b : (UScalar.cast .U32 k : Std.U32).val = k.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    peel h with i5 c
    have c : i5.val = k.val + 1 := by
      have : i5.val = (UScalar.cast .U32 k : Std.U32).val + (1#u32 : Std.U32).val := by
        sum32 c using (by rw [b]; simp; omega)
      rw [this,b]; rfl
    peel h with i6 d
    obtain rfl := same d
    cases same h
    have v : (i3 ||| i5).val = 2^24*6 + (k.val+1) := by
      rw [UScalar.val_or,a,c,Nat.two_pow_add_eq_or_of_lt (by omega)]
    obtain ⟨x,y⟩ := encoded v (by omega)
    refine .inr (.inr ⟨none_,local_,room,_,k.val,rfl,⟨x,by omega,by omega,beq_eq_false_iff_ne.mpr (by omega),by omega⟩,?_⟩)
    let P := fun x : Std.U64 × Std.U64 => decide (x.1.val ≤ value.val ∧ value.val < min (x.1.val+x.2.val) (2^64-1))
    have found : ∃ h : o.ranges.val.findIdx P < o.ranges.val.length, k.val = o.ranges.val.findIdx P := by
      split at found
      · rename_i lt
        cases same found
        exact ⟨lt,by simp [P]⟩
      · cases same found
    obtain ⟨lt,at_⟩ := found
    have hit := List.findIdx_getElem (w := lt)
    have hit : value.val < 2^64-1 := by simp only [P,decide_eq_true_eq] at hit; omega
    have same_ : (fun x : Std.U64 × Std.U64 => decide (x.1.val ≤ num o.data.val p.val 8 ∧ num o.data.val p.val 8 < x.1.val+x.2.val)) = P := by
      funext x
      simp only [P,← value_]
      rw [decide_eq_decide]
      constructor
      · rintro ⟨a,b⟩; exact ⟨a,by omega⟩
      · rintro ⟨a,b⟩; exact ⟨a,by omega⟩
    rw [same_,List.findIdx?_eq_some_iff_findIdx_eq]
    exact ⟨by omega,at_.symm⟩

/-- What `slot_relocation` does, unless the slot has a relocation and isn't lazy. -/
theorem relocation_steps {o : Object} {sc : bald_macho_indirect_slots.Section} {slot : Std.Usize} {covered lazy_ : Bool} {r}
    (is_lazy : lazy_ = decide ((sc.flags &&& bald_macho_types.SECTION_TYPE) = bald_macho_types.S_LAZY_SYMBOL_POINTERS)) (goes : covered = true → lazy_ = true)
    (room : sc.offset.val + 8*slot.val ≤ o.data.val.length) (h : slot_relocation (σ := σ) o sc 8#u64 slot covered = ok (.Ok r)) :
    ∃ e, listed_symbol (σ := σ) o sc slot = ok (.Ok e) ∧
      ((covered = true ∧ ¬ (e.val.testBit 31 = false ∧ e.val.testBit 30 = false) ∧ r = none) ∨
      (covered = true → e.val.testBit 31 = false ∧ e.val.testBit 30 = false) ∧ ∃ p info, p.val = sc.offset.val + 8*slot.val ∧ slot_target (σ := σ) o e p = ok (.Ok info) ∧
        ((info = none ∧ r = none) ∨ ∃ i rep, info = some i ∧ r = some (i,rep) ∧
          (rep = true → lazy_ = true ∧ e.val.testBit 31 = false ∧ e.val.testBit 30 = false) ∧
          (rep = false → lazy_ = true → e.val.testBit 31 = false ∧ e.val.testBit 30 = false → covered = false ∧
            ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) o.data { start := p } = ok s ∧
              bald_macho_indirect_slots.has_value s 8#usize = ok false))) := by
  have eight : (UScalar.cast .Usize (8#u64 : Std.U64) : Std.Usize) = 8#usize := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with h | h <;> simp [h])
  unfold slot_relocation at h
  peel h with i is
  obtain rfl := same is
  -- The place of the slot, in either overflow mode.
  have place : ∀ {a p : Std.Usize}, (slot * 8#usize = ok a ∨ lift (Std.Usize.wrapping_mul slot 8#usize) = ok a) →
      ((UScalar.cast .Usize sc.offset : Std.Usize) + a = ok p ∨ lift (Std.Usize.wrapping_add (UScalar.cast .Usize sc.offset) a) = ok p) → p.val = sc.offset.val + 8*slot.val := by
    intro a p times sum
    have cap := o.data.property
    have times : a.val = slot.val * 8 := by
      have : a.val = slot.val * (8#usize : Std.Usize).val := by
        rcases times with t | t
        · exact ParseRun.times t
        · exact ParseRun.scaled t (Nat.le_trans (by simp; omega) cap)
      simpa using this
    have := widened sc.offset
    have : p.val = (UScalar.cast .Usize sc.offset : Std.Usize).val + a.val := by
      rcases sum with t | t
      · exact ParseRun.plus t
      · exact ParseRun.wrapped (m := o.data.len) t (by simp; omega)
    omega
  cases covered with
  | true =>
    have l := goes rfl
    have l' := l
    rw [is_lazy] at l
    have l := of_decide_eq_true l
    simp only [ite_true,l] at h
    peel h with r1 listed
    pass h with e is
    subst is
    refine ⟨e,listed,?_⟩
    peel h with m is
    obtain rfl := same is
    peel h with z is
    obtain rfl := same is
    split at h
    · rename_i named
      have named' := bits_of.mp named
      refine .inr ⟨fun _ => named',?_⟩
      peel h with off is
      obtain rfl := same is
      peel h with w is
      obtain rfl := same is
      rw [eight] at h
      peel h with a times
      peel h with p sum
      have p_ := place (by first | exact .inl times | exact .inr times) (by first | exact .inl sum | exact .inr sum)
      peel h with r2 found
      pass h with info is
      subst is
      refine ⟨p,info,p_,found,?_⟩
      cases info with
      | none => cases same h; exact .inl ⟨rfl,rfl⟩
      | some i =>
        cases same h
        exact .inr ⟨i,true,rfl,rfl,fun _ => ⟨l',named'⟩,fun no => by cases no⟩
    · rename_i named
      cases same h
      exact .inl ⟨rfl,mt bits_of.mpr named,rfl⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false] at h
    peel h with r1 listed
    pass h with e is
    subst is
    refine ⟨e,listed,.inr ⟨fun c => (by cases c),?_⟩⟩
    peel h with m is
    obtain rfl := same is
    peel h with z is
    obtain rfl := same is
    peel h with off is
    obtain rfl := same is
    peel h with w is
    obtain rfl := same is
    rw [eight] at h
    peel h with a times
    peel h with p sum
    have p_ := place (by first | exact .inl times | exact .inr times) (by first | exact .inl sum | exact .inr sum)
    peel h with r2 found
    pass h with info is
    subst is
    refine ⟨p,info,p_,found,?_⟩
    cases info with
    | none => cases same h; exact .inl ⟨rfl,rfl⟩
    | some i =>
      dsimp only at h
      split at h
      · rename_i l
        have l' : lazy_ = true := by rw [is_lazy]; exact decide_eq_true l
        split at h
        · rename_i named
          have named' := bits_of.mp named
          peel h with s cut
          peel h with w is
          obtain rfl := same is
          peel h with rep value
          cases same h
          exact .inr ⟨i,rep,rfl,rfl,fun _ => ⟨l',named'⟩,fun no _ _ => ⟨rfl,s,cut,no ▸ value⟩⟩
        · rename_i named
          cases same h
          exact .inr ⟨i,false,rfl,rfl,fun no => (by cases no),fun _ _ x => absurd (bits_of.mpr x) named⟩
      · rename_i l
        have l' : ¬ lazy_ = true := by rw [is_lazy]; exact fun x => l (of_decide_eq_true x)
        cases same h
        exact .inr ⟨i,false,rfl,rfl,fun no => (by cases no),fun _ x => absurd x l'⟩

/-- A record as `Record.decode` reads it. -/
def recordOf (r : RelocationInfo) : MachoLink.Reloc.Record :=
  ⟨r.r_address.val.toNat,r.r_info.val % 2^24,r.r_info.val/2^24 % 2 == 1,r.r_info.val/2^25 % 4,r.r_info.val/2^27 % 2 == 1,r.r_info.val/2^28⟩

/-- A section of pointers, and the tables that say where they lead. -/
structure Pointed (o : Object) (sc : bald_macho_indirect_slots.Section) (s : MachoLink.Section) (places : Array (Nat × Nat)) (table : ByteArray)
    (numbers : Array (Option Nat)) : Prop where
  wide : o.is32 = false
  flags : s.flags = sc.flags.val
  size : s.size = sc.size.val
  reserved1 : s.reserved1 = sc.reserved1.val
  room : sc.offset.val + sc.size.val ≤ o.data.val.length
  data : s.data = bytes (field o.data.val sc.offset.val sc.size.val)
  listed : o.indirect.1.val + 4*o.indirect.2.val ≤ o.data.val.length
  table : table = bytes (field o.data.val o.indirect.1.val (4*o.indirect.2.val))
  places : places.toList = o.ranges.val.map fun x => (x.1.val,x.2.val)
  numbers : numbers.size = o.symbol_count.val

theorem value_ok {d : Slice Std.U8} {b : Bool} (h : bald_macho_indirect_slots.has_value d 8#usize = ok b) (none_ : b = false) :
    8 ≤ d.val.length ∧ ∀ x ∈ d.val.take 8, x = 0#u8 := by
  unfold bald_macho_indirect_slots.has_value at h
  peel h with s cut
  peel h with it start
  cases same start
  rw [core.slice.iter.IteratorSliceIter.any_eq _ () (fun x => decide (x ≠ 0#u8)) (fun x => by
    show ok (x != 0#u8,()) = _
    by_cases c : x = 0#u8 <;> simp [c])] at h
  simp only [Std.bind_ok,List.drop_zero] at h
  have h := (same h).trans none_
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at cut
  split at cut
  all_goals first
    | exact (failed cut).elim
    | (rename_i le
       cases same cut
       refine ⟨by simpa using le,fun x hx => ?_⟩
       have := List.any_eq_false.mp h x (by simpa [List.slice] using hx)
       exact UScalar.eq_of_val_eq (by simpa using this))

theorem relocation_ok (pods : Pods σ) {o : Object} {sc : bald_macho_indirect_slots.Section} {s : MachoLink.Section} {places table numbers} (at_ : Pointed o sc s places table numbers)
    {slot : Std.Usize} {covered : Bool} {r} {t : Option MachoLink.Target} {offset : Std.I32} (inside : 8*slot.val + 8 ≤ sc.size.val) (offset_ : offset.val = 8*slot.val)
    (h : slot_relocation (σ := σ) o sc 8#u64 slot covered = ok (.Ok r)) (lean : MachoLink.Read.slotTarget s places table numbers covered slot.val = .ok t) :
    MachoLink.Bald.Finds s (·.target places.size numbers) covered slot.val (r.map fun x => (recordOf ⟨offset,x.1⟩,x.2)) t := by
  have lazy_ : (sc.flags &&& bald_macho_types.SECTION_TYPE) = bald_macho_types.S_LAZY_SYMBOL_POINTERS ↔ s.flags % 256 = 7 := by
    rw [at_.flags,← type_same]
    constructor
    · intro h; rw [h]; simp [bald_macho_types.S_LAZY_SYMBOL_POINTERS]
    · intro h; apply UScalar.eq_of_val_eq; rw [h]; simp [bald_macho_types.S_LAZY_SYMBOL_POINTERS]
  have cast_i (i : Std.U32) {n : Nat} {x : Bool} (e : Encodes i n x) : recordOf ⟨offset,i⟩ = ⟨8*slot.val,n,false,3,x,0⟩ := by
    obtain ⟨a,b,c,d,f⟩ := e
    simp only [recordOf,a,b,c,d,f,offset_]
    congr 1
  -- Without a table entry there is nothing to do.
  by_cases skip : covered = true ∧ ¬ s.flags % 256 = 7
  · obtain ⟨rfl,other⟩ := skip
    unfold slot_relocation at h
    peel h with i is
    obtain rfl := same is
    simp only [ite_true,mt lazy_.mp other,ite_false] at h
    cases same h
    unfold MachoLink.Read.slotTarget at lean
    have test : (true && s.flags % 256 != 7) = true := by simpa using other
    rw [ite_eq_left test] at lean
    cases lean
    exact .inl ⟨rfl,rfl⟩
  have goes : covered = true → s.flags % 256 = 7 := fun c => Classical.byContradiction fun n => skip ⟨c,n⟩
  have room := at_.room
  obtain ⟨e,listed,rest⟩ := relocation_steps (lazy_ := decide ((sc.flags &&& bald_macho_types.SECTION_TYPE) = bald_macho_types.S_LAZY_SYMBOL_POINTERS)) rfl
    (fun c => decide_eq_true (lazy_.mpr (goes c))) (by omega) h
  obtain ⟨low,entry⟩ := listed_ok pods at_.listed listed
  -- The Lean linker reads the same entry.
  unfold MachoLink.Read.slotTarget at lean
  have test : (covered && s.flags % 256 != 7) = false := by
    cases covered with
    | false => rfl
    | true => simp [goes rfl]
  rw [ite_eq_right (by simp [test])] at lean
  obtain ⟨e',read,lean⟩ := CoreLink.bind_ok.mp lean
  have read := field_num (at_.table ▸ read)
  have : e' = e.val := by
    rw [read,entry,num_part _ _ _ _ _ (by rw [at_.reserved1]; omega),at_.reserved1]
  subst this
  rcases rest with ⟨rfl,other,rfl⟩ | ⟨named,p,info,p_,found,what⟩
  · -- It has a relocation, which stays.
    by_cases b30 : e.val.testBit 30 = true
    · rw [ite_eq_left b30] at lean
      cases lean; exact .inl ⟨rfl,rfl⟩
    · rw [ite_eq_right b30] at lean
      have b31 : e.val.testBit 31 = true := by
        cases c : e.val.testBit 31 with
        | true => rfl
        | false => exact absurd ⟨c,by simpa using b30⟩ other
      rw [ite_eq_left b31] at lean
      cases lean; exact .inl ⟨rfl,rfl⟩
  rcases target_ok pods at_.wide found with ⟨b30,rfl⟩ | ⟨b30,b31,few,i,rfl,enc⟩ | ⟨b30,b31,fits,i,k,rfl,enc,find⟩
  · rcases what with ⟨_,rfl⟩ | ⟨_,_,no,_⟩
    · rw [ite_eq_left b30] at lean
      cases lean; exact .inl ⟨rfl,rfl⟩
    · cases no
  · rcases what with ⟨no,_⟩ | ⟨i',rep,e1,rfl,yes,no⟩
    · cases no
    cases e1
    rw [ite_eq_right (by simp [b30]),ite_eq_right (by simp [b31])] at lean
    split at lean
    · rename_i k known
      cases lean
      refine .inr ⟨_,rep,_,rfl,rfl,?_⟩
      dsimp only
      rw [cast_i i enc]
      refine ⟨rfl,rfl,rfl,rfl,?_,fun c => ⟨lazy_.mp (of_decide_eq_true (yes c).1),k,rfl⟩,fun c type _ => ?_⟩
      · simp only [MachoLink.Bald.raw,MachoLink.Read.Raw.target,ite_true,known]; rfl
      · obtain ⟨c1,s1,cut,value⟩ := no c (decide_eq_true (lazy_.mpr type)) ⟨b31,b30⟩
        refine ⟨c1,?_⟩
        obtain ⟨long,zeros⟩ := value_ok value rfl
        have cut : s1.val = o.data.val.drop p.val := by
          simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at cut
          split at cut
          all_goals first
            | exact (failed cut).elim
            | (cases same cut; simp)
        intro j lo hi
        rw [at_.data]
        have there : (field o.data.val sc.offset.val sc.size.val)[j]? = some 0#u8 := by
          have : (s1.val.take 8)[j - 8*slot.val]? = (field o.data.val sc.offset.val sc.size.val)[j]? := by
            rw [cut,List.getElem?_take_of_lt (by omega),List.getElem?_drop]
            simp only [field]
            rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop]
            congr 1; omega
          rw [← this]
          have inside : j - 8*slot.val < (s1.val.take 8).length := by rw [List.length_take]; omega
          rw [List.getElem?_eq_getElem inside,zeros _ (List.getElem_mem inside)]
        have : (bytes (field o.data.val sc.offset.val sc.size.val)).data[j]? = (field o.data.val sc.offset.val sc.size.val)[j]?.map raw := by simp [bytes]
        rw [this,there]; rfl
    · cases lean
  · rcases what with ⟨no,_⟩ | ⟨i',rep,e1,rfl,yes,no⟩
    · cases no
    cases e1
    rw [ite_eq_right (by simp [b30]),ite_eq_left b31] at lean
    have free : covered = false := by
      cases covered with
      | false => rfl
      | true => rw [(named rfl).1] at b31; cases b31
    subst free
    simp only [Bool.false_eq_true,ite_false] at lean
    obtain ⟨value,read,lean⟩ := CoreLink.bind_ok.mp lean
    have value_ : value = num o.data.val p.val 8 := by
      have read := field_num (v := value) (at_.data ▸ read)
      rw [read,num_part _ _ _ _ _ inside,p_]
    subst value_
    have same_ : places.findIdx? (fun x => decide (x.1 ≤ num o.data.val p.val 8 ∧ num o.data.val p.val 8 < x.1+x.2)) = some k := by
      have e : places = (o.ranges.val.map fun x => (x.1.val,x.2.val)).toArray := by rw [← at_.places]
      rw [e,List.findIdx?_toArray,List.findIdx?_map]
      exact find
    split at lean
    · rename_i k' found'
      cases lean
      have : k' = k := Option.some.inj (found'.symm.trans same_)
      subst this
      refine .inr ⟨_,rep,_,rfl,rfl,?_⟩
      dsimp only
      rw [cast_i i enc]
      refine ⟨rfl,rfl,rfl,rfl,?_,fun c => (by rw [(yes c).2.1] at b31; cases b31),fun _ _ ⟨_,x⟩ => by cases x⟩
      have inside : k' < places.size := (Array.findIdx?_eq_some_iff_getElem.mp same_).1
      simp only [MachoLink.Bald.raw,MachoLink.Read.Raw.target,Bool.false_eq_true,ite_false]
      rw [CoreLink.require,ite_eq_left (by simp; omega)]
      rfl
    · cases lean

#print axioms relocation_ok

end MachoInput
