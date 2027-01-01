import MachoSlotRuns

/-! The selector stubs of a patched image: one row for each stub at a fixed stride, and how often each is used. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_macho_incr_slots_state.objc_slots
namespace MachoSelectorSlots
set_option linter.unusedSimpArgs false

/-- The two counters share a word and come back from it. -/
theorem packed_back (u : Users) : ∃ w, Users.packed u = ok w ∧ w.val = u.live.val + 2^32 * u.strong.val ∧ Users.unpack w = ok u := by
  have live : (core.convert.num.FromU64U32.from u.live).val = u.live.val := by simp
  have strong : (core.convert.num.FromU64U32.from u.strong).val = u.strong.val := by simp
  have small := u.live.hBounds
  have small' := u.strong.hBounds
  simp only [UScalarTy.U32_numBits_eq] at small small'
  generalize a_ : core.convert.num.FromU64U32.from u.live = a at live
  generalize b_ : core.convert.num.FromU64U32.from u.strong = b at strong
  have high : ((b.bv : BitVec 64) <<< 32).toNat = 2^32 * u.strong.val := by
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]; change b.val * _ % _ = _; rw [strong]; omega
  have low : (a.bv : BitVec 64).toNat = u.live.val := live
  have value : ((a.bv : BitVec 64) ||| (b.bv : BitVec 64) <<< 32).toNat = u.live.val + 2^32 * u.strong.val := by
    rw [BitVec.toNat_or,low,high,Nat.or_comm,← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  refine ⟨⟨(a.bv : BitVec 64) ||| (b.bv : BitVec 64) <<< 32⟩,?_,value,?_⟩
  · unfold Users.packed
    simp only [a_,b_,lift,bind_ok,Straight.shl b 32#i32 (by decide)]
    rfl
  · unfold Users.unpack
    simp only [lift,bind_ok,Straight.shr (⟨(a.bv : BitVec 64) ||| (b.bv : BitVec 64) <<< 32⟩ : Std.U64) 32#i32 (by decide),ok.injEq]
    cases u
    simp only [Users.mk.injEq] at *
    constructor
    · apply UScalar.eq_of_val_eq
      change (((a.bv : BitVec 64) ||| (b.bv : BitVec 64) <<< 32).setWidth 32).toNat = _
      rw [BitVec.toNat_setWidth,value]; omega
    · apply UScalar.eq_of_val_eq
      change ((((a.bv : BitVec 64) ||| (b.bv : BitVec 64) <<< 32) >>> 32).setWidth 32).toNat = _
      rw [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,value,Nat.shiftRight_eq_div_pow]; omega

/-- Stub `i` is `i` strides after the first. -/
structure Placed (base stride : Nat) (l : List ObjcSlot) : Prop where
  at_ : ∀ i (h : i < l.length), l[i].stub.val = base + i * stride

def width (t : Table) : Nat := t.stride.inner.val.val

theorem width_pos (t : Table) : 0 < width t := Nat.pos_of_ne_zero t.stride.inner.property

/-- An address has an index exactly if a stub starts there. -/
theorem index_exact (t : Table) (placed : Placed t.base.val (width t) t.slots.val) (a : Std.U64) :
    ∃ r, Table.index t a = ok r ∧ ∀ i : Std.Usize, r = some i ↔ ∃ h : i.val < t.slots.val.length, t.slots.val[i.val].stub = a := by
  have pos := width_pos t
  have cap := t.slots.property
  have where_ (i : Nat) (h : i < t.slots.val.length) : t.slots.val[i].stub = a ↔ t.base.val + i * width t = a.val := by
    rw [UScalar.eq_equiv,placed.at_ i h]
  have sub := U64.checked_sub_bv_spec a t.base
  unfold Table.index
  cases d : U64.checked_sub a t.base with
  | none =>
    rw [d] at sub
    have sub : a.val < t.base.val := sub
    refine ⟨none,by simp [lift,core.option.Try.branch,core.option.FromResidual.from_residual],fun i => ?_⟩
    simp only [reduceCtorEq,false_iff,not_exists]
    intro h
    rw [where_]; omega
  | some z =>
    rw [d] at sub
    obtain ⟨le,zv,-⟩ := sub
    obtain ⟨q,quot,qv⟩ : ∃ q : Std.U64, bald_macho_incr_slots_state.U64.Insts.CoreOpsArithDivNonZeroU64NonZeroU64InnerU64.div z t.stride = ok q ∧ q.val = z.val / width t := by
      obtain ⟨q,go,qv⟩ := UScalar.div_spec z (y := t.stride.inner.val) t.stride.inner.property
      exact ⟨q,by simpa [bald_macho_incr_slots_state.U64.Insts.CoreOpsArithDivNonZeroU64NonZeroU64InnerU64.div] using go,qv⟩
    -- Only this index can have the address.
    have sole (i : Nat) (h : i < t.slots.val.length) (is : t.slots.val[i].stub = a) : i = q.val := by
      have := (where_ i h).mp is
      rw [qv,show z.val = i * width t by omega,Nat.mul_div_cancel _ pos]
    obtain ⟨r,conv,fits,big⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec q)
    simp only [lift,bind_ok,core.option.Try.branch,quot,conv]
    by_cases small : q.val ≤ Std.Usize.max
    · obtain ⟨j,rfl,jv⟩ := fits small
      simp only [core.result.Result.ok,bind_ok,core.option.Try.branch]
      by_cases inside : j.val < t.slots.val.length
      · have look : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice ObjcSlot) t.slots.deref j = ok (some t.slots.val[j.val]) := by
          simp [core.slice.Slice.get,core.slice.index.Usize.get,inside,alloc.vec.Vec.deref]
        rw [look]
        by_cases hit : t.slots.val[j.val].stub = a
        · refine ⟨some j,by simp [core.option.Try.branch,core.bool.Bool.then_some,hit],fun i => ?_⟩
          rw [Option.some.injEq]
          constructor
          · rintro rfl; exact ⟨inside,hit⟩
          · rintro ⟨h,is⟩; exact UScalar.eq_of_val_eq (by rw [sole _ h is,jv])
        · refine ⟨none,by simp [core.option.Try.branch,core.bool.Bool.then_some,hit],fun i => ?_⟩
          simp only [reduceCtorEq,false_iff,not_exists]
          intro h is
          have := sole _ h is
          have : i = j := UScalar.eq_of_val_eq (by omega)
          subst this; exact hit is
      · have look : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice ObjcSlot) t.slots.deref j = ok none := by
          simp [core.slice.Slice.get,core.slice.index.Usize.get,inside,alloc.vec.Vec.deref]
        rw [look]
        refine ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],fun i => ?_⟩
        simp only [reduceCtorEq,false_iff,not_exists]
        intro h is
        have := sole _ h is; omega
    · obtain rfl := big (by omega)
      refine ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual,core.result.Result.ok],fun i => ?_⟩
      simp only [reduceCtorEq,false_iff,not_exists]
      intro h is
      have := sole _ h is; omega

/-- A lookup finds exactly the stub that starts at the address. An address inside a stub finds nothing. -/
theorem get_exact (t : Table) (placed : Placed t.base.val (width t) t.slots.val) (a : Std.U64) :
    ∃ r, Slots.get (some t) a = ok r ∧ ∀ s, r = some s ↔ s ∈ t.slots.val ∧ s.stub = a := by
  obtain ⟨r,go,is⟩ := index_exact t placed a
  unfold Slots.get
  simp only [core.option.Option.as_ref,bind_ok,core.option.Try.branch,go]
  cases r with
  | none =>
    refine ⟨none,by simp [core.option.FromResidual.from_residual],fun s => ?_⟩
    simp only [reduceCtorEq,false_iff,not_and]
    intro m hit
    obtain ⟨i,h,rfl⟩ := List.getElem_of_mem m
    have cap := t.slots.property
    have := (is (Usize.ofNatCore i (by scalar_tac))).mpr ⟨by simpa using h,by simpa using hit⟩
    cases this
  | some i =>
    obtain ⟨h,hit⟩ := (is i).mp rfl
    refine ⟨some t.slots.val[i.val],?_,fun s => ?_⟩
    · simp [alloc.vec.Vec.index_usize,h]
    · rw [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨List.getElem_mem h,hit⟩
      · rintro ⟨m,hit'⟩
        obtain ⟨j,h',rfl⟩ := List.getElem_of_mem m
        have cap := t.slots.property
        have := (is (Usize.ofNatCore j (by scalar_tac))).mpr ⟨by simpa using h',by simpa using hit'⟩
        have := congrArg UScalar.val (Option.some.inj this)
        simp at this
        simp [this]

/-- Rows in the order of their addresses make a table with the same rows. -/
theorem table_exact (stride : core.num.nonzero.NonZero Std.U64 core.num.niche_types.NonZeroU64Inner) (slots : alloc.vec.Vec ObjcSlot)
    (first : ObjcSlot) (rest : List ObjcSlot) (is : slots.val = first :: rest) (placed : Placed first.stub.val stride.inner.val.val slots.val) :
    Slots.table stride slots = ok (some ⟨slots,first.stub,stride⟩) := by
  have cap := slots.property
  have through : ∀ (left : Nat) (index : Std.Usize), index.val + left = slots.val.length → Slots.table_loop stride slots first.stub index = ok () := by
    intro left
    induction left with
    | zero =>
      intro index all
      unfold Slots.table_loop
      rw [loop.eq_def]
      simp [Slots.table_loop.body,show ¬ index.val < slots.val.length by omega]
    | succ left ih =>
      intro index all
      have inside : index.val < slots.val.length := by omega
      have stub := placed.at_ index.val inside
      have small := slots.val[index.val].stub.hBounds
      have wide : (UScalar.cast .U64 index).val = index.val := by
        have fit := index.hBounds
        simp only [UScalarTy.Usize_numBits_eq] at fit
        rw [UScalar.cast_val_eq,UScalarTy.U64_numBits_eq]
        refine Nat.mod_eq_of_lt ?_
        rcases System.Platform.numBits_eq with w | w <;> rw [w] at fit <;> omega
      have pos := Nat.pos_of_ne_zero stride.inner.property
      obtain ⟨m,mul,wmul,mv⟩ := Straight.times64 (UScalar.cast .U64 index) stride.inner.val (by rw [wide]; scalar_tac)
      obtain ⟨a,add,wadd,av⟩ := Straight.plus64 first.stub m (by rw [mv,wide]; scalar_tac)
      obtain ⟨n,inc,winc,nv⟩ := Straight.plusSize index 1#usize (by change _ + 1 ≤ _; omega)
      have nv : n.val = index.val + 1 := nv
      have same : slots.val[index.val].stub = a := UScalar.eq_of_val_eq (by rw [stub,av,mv,wide])
      have step : Slots.table_loop.body stride slots first.stub index = ok (cont n) := by
        simp [Slots.table_loop.body,inside,alloc.vec.Vec.index_usize,lift,mul,wmul,add,wadd,inc,winc,same,massert]
      unfold Slots.table_loop
      rw [loop.eq_def]
      simp only [step,bind_ok]
      exact ih n (by omega)
  unfold Slots.table
  have head : core.slice.Slice.first slots.deref = ok (some first) := by simp [core.slice.Slice.first,alloc.vec.Vec.deref,is]
  simp only [head,bind_ok,through slots.val.length 0#usize (by simp)]

/-- `after` is `before` with every row used as often again as `refs` names it. -/
structure Used (before after : List ObjcSlot) (refs : List Std.U64) : Prop where
  size : after.length = before.length
  row : ∀ i (h : i < before.length) (h' : i < after.length), after[i].stub = before[i].stub ∧ after[i].selref = before[i].selref ∧
    after[i].string = before[i].string ∧ after[i].span = before[i].span ∧
    after[i].users.live.val = before[i].users.live.val + refs.count before[i].stub ∧
    after[i].users.strong.val = before[i].users.strong.val + refs.count before[i].stub

/-- Every reference is to a stub, and no counter overflows. -/
def Fits (l : List ObjcSlot) (refs : List Std.U64) : Prop :=
  (∀ a ∈ refs, ∃ s ∈ l, s.stub = a) ∧ ∀ s ∈ l, s.users.live.val + refs.count s.stub < 2^32 ∧ s.users.strong.val + refs.count s.stub < 2^32

/-- One more use of row `j`. -/
private theorem one_more {l m : List ObjcSlot} {j : Nat} {x : Std.U64} {xs : List Std.U64} (hj : j < l.length) (size : m.length = l.length)
    (sole : ∀ k (h : k < l.length), l[k].stub = x ↔ k = j)
    (new : m[j].stub = l[j].stub ∧ m[j].selref = l[j].selref ∧ m[j].string = l[j].string ∧ m[j].span = l[j].span ∧
      m[j].users.live.val = l[j].users.live.val + 1 ∧ m[j].users.strong.val = l[j].users.strong.val + 1)
    (old : ∀ k (h : k < l.length), k ≠ j → m[k] = l[k]) :
    (Fits l (x :: xs) ↔ Fits m xs) ∧ ∀ u, Used m u xs → Used l u (x :: xs) := by
  have both (k : Nat) (h : k < l.length) : m[k].stub = l[k].stub ∧ m[k].selref = l[k].selref ∧ m[k].string = l[k].string ∧ m[k].span = l[k].span ∧
      m[k].users.live.val + xs.count m[k].stub = l[k].users.live.val + (x :: xs).count l[k].stub ∧
      m[k].users.strong.val + xs.count m[k].stub = l[k].users.strong.val + (x :: xs).count l[k].stub := by
    rw [List.count_cons]
    by_cases e : k = j
    · subst e
      obtain ⟨a,b,c,d,e,f⟩ := new
      have : l[k].stub = x := (sole k h).mpr rfl
      simp only [a,b,c,d,e,f,this,beq_self_eq_true,ite_true,true_and]
      omega
    · have : ¬ x = l[k].stub := fun h' => e ((sole k h).mp h'.symm)
      rw [old k h e]
      simp [this]
  have whole (l : List ObjcSlot) (p : ObjcSlot → Prop) : (∀ s ∈ l, p s) ↔ ∀ k (h : k < l.length), p l[k] := List.forall_mem_iff_getElem
  refine ⟨?_,fun u used => ⟨used.size.trans size,fun k h h' => ?_⟩⟩
  · unfold Fits
    rw [whole,whole]
    refine and_congr ?_ ?_
    · have there (a : Std.U64) : (∃ s ∈ m, s.stub = a) ↔ ∃ s ∈ l, s.stub = a := by
        constructor
        · rintro ⟨s,i,rfl⟩
          obtain ⟨k,h,rfl⟩ := List.getElem_of_mem i
          exact ⟨l[k],List.getElem_mem _,(both k (by omega)).1.symm⟩
        · rintro ⟨s,i,rfl⟩
          obtain ⟨k,h,rfl⟩ := List.getElem_of_mem i
          exact ⟨m[k],List.getElem_mem _,(both k h).1⟩
      simp only [there,List.forall_mem_cons]
      exact ⟨fun h => h.2,fun h => ⟨⟨l[j],List.getElem_mem hj,(sole j hj).mpr rfl⟩,h⟩⟩
    · constructor
      · intro h k hk
        obtain ⟨_,_,_,_,a,b⟩ := both k (by omega)
        have := h k (by omega)
        omega
      · intro h k hk
        obtain ⟨_,_,_,_,a,b⟩ := both k hk
        have := h k (by omega)
        omega
  · obtain ⟨a,b,c,d,e,f⟩ := used.row k (by omega) h'
    obtain ⟨a',b',c',d',e',f'⟩ := both k h
    exact ⟨a.trans a',b.trans b',c.trans c',d.trans d',by omega,by omega⟩

/-- Counting succeeds exactly if every reference is to a stub and no counter overflows. It adds each stub's uses to both
counters and changes nothing else. -/
theorem count_exact {I : Type} (it : core.iter.traits.iterator.Iterator I Std.U64) : ∀ (refs : List Std.U64) (i : I) (t : Table),
    it.Yields i refs → Placed t.base.val (width t) t.slots.val →
    ∃ r u, Slots.count it (some t) i = ok (r,some u) ∧ (r = .Ok () ↔ Fits t.slots.val refs) ∧
      (r = .Ok () → u.base = t.base ∧ u.stride = t.stride ∧ Used t.slots.val u.slots.val refs)
  | [], i, t, .nil ends, placed => by
    refine ⟨.Ok (),t,?_,by simp [Fits]; intro s _; exact ⟨s.users.live.hBounds,s.users.strong.hBounds⟩,
      fun _ => ⟨rfl,rfl,⟨rfl,by simp⟩⟩⟩
    unfold Slots.count Slots.count_loop
    rw [loop.eq_def]
    simp [Slots.count_loop.body,ends]
  | x :: xs, i, t, .cons (t := i') step rest, placed => by
    obtain ⟨r,look,is⟩ := index_exact t placed x
    unfold Slots.count Slots.count_loop
    rw [loop.eq_def]
    cases r with
    | none =>
      have body : Slots.count_loop.body it i (some t) = ok (done (.Err .Malformed,some t)) := by
        simp [Slots.count_loop.body,step,core.option.Option.as_mut,core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,look,
          core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      refine ⟨.Err .Malformed,t,by simp only [body,bind_ok],?_,by simp⟩
      simp only [reduceCtorEq,false_iff]
      rintro ⟨all,-⟩
      obtain ⟨s,m,hit⟩ := all x (List.mem_cons_self ..)
      obtain ⟨k,h,rfl⟩ := List.getElem_of_mem m
      have cap := t.slots.property
      have := (is (Usize.ofNatCore k (by scalar_tac))).mpr ⟨by simpa using h,by simpa using hit⟩
      cases this
    | some j =>
      obtain ⟨hj,hit⟩ := (is j).mp rfl
      have cap := t.slots.property
      have sole (k : Nat) (h : k < t.slots.val.length) : t.slots.val[k].stub = x ↔ k = j.val := by
        constructor
        · intro e
          have := (is (Usize.ofNatCore k (by scalar_tac))).mpr ⟨by simpa using h,by simpa using e⟩
          have := congrArg UScalar.val (Option.some.inj this)
          simpa using this.symm
        · rintro rfl; exact hit
      let old := t.slots.val[j.val]
      have read : t.slots.index_mut_usize j = ok (old,t.slots.set j) := by
        obtain ⟨⟨a,b⟩,go,av,bv⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec t.slots j hj)
        rw [go,av,bv]
      -- A full counter ends the count.
      have full (many : 2^32 ≤ old.users.live.val + 1 ∨ 2^32 ≤ old.users.strong.val + 1) : ¬ Fits t.slots.val (x :: xs) := by
        rintro ⟨-,all⟩
        have := all old (List.getElem_mem hj)
        rw [show old.stub = x from hit,List.count_cons_self] at this
        omega
      have kept : t.slots.set j old = t.slots := by
        apply alloc.vec.Vec.ext
        simp [old]
      have live := U32.checked_add_bv_spec old.users.live 1#u32
      have strong := U32.checked_add_bv_spec old.users.strong 1#u32
      cases l_ : U32.checked_add old.users.live 1#u32 with
      | none =>
        rw [l_] at live
        have live : Std.U32.max < old.users.live.val + 1 := live
        have body : Slots.count_loop.body it i (some t) = ok (done (.Err .DoesNotFit,some t)) := by
          simp [Slots.count_loop.body,step,core.option.Option.as_mut,core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,look,
            core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,read,l_,lift,kept]
        exact ⟨.Err .DoesNotFit,t,by simp only [body,bind_ok],by simp only [reduceCtorEq,false_iff]; exact full (.inl (by scalar_tac)),by simp⟩
      | some a =>
        rw [l_] at live
        have av : a.val = old.users.live.val + 1 := live.2.1
        cases s_ : U32.checked_add old.users.strong 1#u32 with
        | none =>
          rw [s_] at strong
          have strong : Std.U32.max < old.users.strong.val + 1 := strong
          have body : Slots.count_loop.body it i (some t) = ok (done (.Err .DoesNotFit,some t)) := by
            simp [Slots.count_loop.body,step,core.option.Option.as_mut,core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,look,
              core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,read,l_,s_,lift,kept]
          exact ⟨.Err .DoesNotFit,t,by simp only [body,bind_ok],by simp only [reduceCtorEq,false_iff]; exact full (.inr (by scalar_tac)),by simp⟩
        | some b =>
          rw [s_] at strong
          have bv : b.val = old.users.strong.val + 1 := strong.2.1
          let new : ObjcSlot := {old with users := {live := a, strong := b}}
          let next : Table := {t with slots := t.slots.set j new}
          have body : Slots.count_loop.body it i (some t) = ok (cont (i',some next)) := by
            simp [Slots.count_loop.body,step,core.option.Option.as_mut,core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,look,
              core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,read,l_,s_,lift,next,new]
          have list : next.slots.val = t.slots.val.set j.val new := by simp [next]
          have size : next.slots.val.length = t.slots.val.length := by rw [list]; simp
          have self : next.slots.val[j.val]'(by omega) = new := by simp [list]
          have others (k : Nat) (h : k < t.slots.val.length) (ne : k ≠ j.val) : next.slots.val[k]'(by omega) = t.slots.val[k] := by
            simp [list,List.getElem_set_ne (Ne.symm ne)]
          obtain ⟨fits,used⟩ := one_more (xs := xs) hj size sole (by rw [self]; exact ⟨rfl,rfl,rfl,rfl,av,bv⟩) others
          have placed' : Placed next.base.val (width next) next.slots.val := ⟨fun k h => by
            by_cases e : k = j.val
            · subst e; rw [self]; exact placed.at_ _ hj
            · rw [others k (by omega) e]; exact placed.at_ k (by omega)⟩
          obtain ⟨r,u,go,ok_,after⟩ := count_exact it xs i' next rest placed'
          refine ⟨r,u,?_,ok_.trans fits.symm,fun h => ?_⟩
          · simp only [body,bind_ok]; exact go
          · obtain ⟨p,q,w⟩ := after h
            exact ⟨p,q,used _ w⟩

#print axioms table_exact
#print axioms count_exact
#print axioms packed_back
#print axioms index_exact
#print axioms get_exact
end MachoSelectorSlots
