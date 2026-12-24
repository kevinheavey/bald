import MergeBook

/-! The order of a section's fragments. A scan sorts them by shard, and keeps
for each its shard and length, so that one pass finds them in input order. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core

/-! ## Tables -/

theorem at_slice {α : Type} {v : Slice α} {i : Std.Usize} : Gives (Slice.index_usize v i) fun x => v.val[i.val]? = some x := by
  intro x ran
  simp only [Slice.index_usize] at ran
  split at ran
  · simp at ran
  · rename_i y eq
    have : y = x := by simpa using ran
    simpa [this] using eq

theorem at_array {α : Type} {n : Std.Usize} {v : Array α n} {i : Std.Usize} :
    Gives (Array.index_usize v i) fun x => v.val[i.val]? = some x := by
  intro x ran
  simp only [Array.index_usize] at ran
  split at ran
  · simp at ran
  · rename_i y eq
    have : y = x := by simpa using ran
    simpa [this] using eq

theorem set_slice {α : Type} {v : Slice α} {i : Std.Usize} {x : α} :
    Gives (Slice.update v i x) fun w => i.val < v.val.length ∧ w.val = v.val.set i.val x := by
  intro w ran
  simp only [Slice.update] at ran
  split at ran
  · simp at ran
  · rename_i y eq
    have := (show _ = w by simpa using ran)
    subst this
    exact ⟨(List.getElem?_eq_some_iff.mp eq).1,by simp⟩

theorem set_array {α : Type} {n : Std.Usize} {v : Array α n} {i : Std.Usize} {x : α} :
    Gives (Array.update v i x) fun w => i.val < v.val.length ∧ w.val = v.val.set i.val x := by
  intro w ran
  simp only [Array.update] at ran
  split at ran
  · simp at ran
  · rename_i y eq
    have := (show _ = w by simpa using ran)
    subst this
    exact ⟨(List.getElem?_eq_some_iff.mp (by simpa using eq)).1,by simp⟩

/-! ## Fragments in input order -/

/-- The shard of a hash. -/
def shardOf (shards : Nat) (f : FragStage) : Nat := (f.h.val / 2^32) &&& (shards - 1)

/-- How many of the first k fragments are in this shard. -/
def before (g : FragStage → Nat) (st : List FragStage) (s : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => before g st s k + match st[k]? with | some f => if g f = s then 1 else 0 | none => 0

/-- Where fragment k starts. -/
def startOf (st : List FragStage) : Nat → Nat
  | 0 => 0
  | k+1 => startOf st k + match st[k]? with | some f => f.len.val | none => 0

/-- The long ones among the first k fragments. -/
def longs (st : List FragStage) : Nat → List (Nat × Nat)
  | 0 => []
  | k+1 => longs st k ++ match st[k]? with | some f => if 2047 ≤ f.len.val then [(startOf st k,f.len.val)] else [] | none => []

theorem before_mono (g : FragStage → Nat) (st : List FragStage) (s : Nat) {j k : Nat} (le : j ≤ k) : before g st s j ≤ before g st s k := by
  induction k with
  | zero => rw [Nat.le_zero.mp le]
  | succ k ih =>
    rcases Nat.le_succ_iff_eq_or_le.mp le with rfl | le
    · exact le_refl _
    · exact (ih le).trans (Nat.le_add_right _ _)

theorem start_mono (st : List FragStage) {j k : Nat} (le : j ≤ k) : startOf st j ≤ startOf st k := by
  induction k with
  | zero => rw [Nat.le_zero.mp le]
  | succ k ih =>
    rcases Nat.le_succ_iff_eq_or_le.mp le with rfl | le
    · exact le_refl _
    · exact (ih le).trans (Nat.le_add_right _ _)

theorem before_step {g : FragStage → Nat} {st : List FragStage} {k : Nat} {f : FragStage} (at_ : st[k]? = some f) (s : Nat) :
    before g st s (k+1) = before g st s k + if g f = s then 1 else 0 := by simp [before,at_]

theorem start_step {st : List FragStage} {k : Nat} {f : FragStage} (at_ : st[k]? = some f) :
    startOf st (k+1) = startOf st k + f.len.val := by simp [startOf,at_]

theorem longs_step {st : List FragStage} {k : Nat} {f : FragStage} (at_ : st[k]? = some f) :
    longs st (k+1) = longs st k ++ if 2047 ≤ f.len.val then [(startOf st k,f.len.val)] else [] := by simp [longs,at_]

theorem longs_grow (st : List FragStage) {j k : Nat} (le : j ≤ k) : longs st j <+: longs st k := by
  induction k with
  | zero => rw [Nat.le_zero.mp le]
  | succ k ih =>
    rcases Nat.le_succ_iff_eq_or_le.mp le with rfl | le
    · exact List.prefix_refl _
    · exact (ih le).trans (List.prefix_append _ _)

/-- A sorted scan of these fragments. The records of a shard keep their order. -/
structure GoodScan {n : Std.Usize} (sec : ScanSec n) (st : List FragStage) (g : FragStage → Nat) : Prop where
  size : sec.order.val.length = st.length
  records : sec.frags.val.length = st.length
  small : st.length < 2^32
  total : startOf st st.length < 2^32
  shards : ∀ f ∈ st, g f < 32
  entry : ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∃ e : Std.U16, sec.order.val[k]? = some e ∧ e.val = min f.len.val 2047 * 32 + g f
  long : sec.long.val.map (fun l => (l.in_off.val,l.len.val)) = longs st st.length
  record : ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∃ (off : Std.U32) (r : FragScan) (start : Std.U32), sec.offsets.val[g f]? = some off ∧
    sec.frags.val[off.val + before g st (g f) k]? = some r ∧ FragScan.new f.h f.h2 start f.len = ok r ∧ start.val = startOf st k
  ends : ∀ f ∈ st, ∃ (off next : Std.U32), sec.offsets.val[g f]? = some off ∧ sec.offsets.val[g f + 1]? = some next ∧
    next.val = off.val + before g st (g f) st.length
  /-- The shards lie one after another in the records, those without fragments too. -/
  runs : ∀ s : Nat, s + 1 < n.val → ∃ a b : Std.U32, sec.offsets.val[s]? = some a ∧ sec.offsets.val[s+1]? = some b ∧ b.val = a.val + before g st s st.length ∧
    b.val ≤ sec.frags.val.length

theorem order_long : ORDER_LONG = ok 2047#u16 := by
  unfold ORDER_LONG ORDER_SHARD_BITS
  rfl

theorem bits : ORDER_SHARD_BITS = 5#u32 := by unfold ORDER_SHARD_BITS; rfl

theorem shl5 (x : Std.U16) : x <<< 5#u32 = ok ⟨x.bv <<< 5⟩ ∧ Std.U16.wrapping_shl x 5#u32 = ⟨x.bv <<< 5⟩ :=
  ⟨Straight.shlBy x 5#u32 (by decide),rfl⟩

theorem shr5 (x : Std.U16) : x >>> 5#u32 = ok ⟨x.bv >>> 5⟩ ∧ Std.U16.wrapping_shr x 5#u32 = ⟨x.bv >>> 5⟩ :=
  ⟨Straight.shrBy x 5#u32 (by decide),rfl⟩

theorem entry_value (sh : Std.Usize) (len : Std.U32) (small : sh.val < 32) :
    Gives (order_entry sh len) fun e => e.val = min len.val 2047 * 32 + sh.val := by
  unfold order_entry
  simp only [order_long,bits,bind_ok,lift,(shl5 _).1,(shl5 _).2]
  refine Gives.ret ?_
  have low : (UScalar.cast .U16 sh).val = sh.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (small.trans (by decide))
  have least : (core.cmp.impls.OrdU32.min len (core.convert.num.FromU32U16.from 2047#u16)).val = min len.val 2047 := by
    simp [core.cmp.impls.OrdU32.min]
    split
    · simp; omega
    · omega
  generalize core.cmp.impls.OrdU32.min len (core.convert.num.FromU32U16.from 2047#u16) = m at least
  have cut : (UScalar.cast .U16 m).val = m.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by show m.val < 2^16; omega)
  rw [UScalar.val_or,low]
  have high : (⟨(UScalar.cast .U16 m).bv <<< 5⟩ : Std.U16).val = m.val * 32 := by
    show ((UScalar.cast .U16 m).bv <<< 5).toNat = _
    rw [BitVec.toNat_shiftLeft]
    have : (UScalar.cast .U16 m).bv.toNat = m.val := cut
    rw [this,Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by show m.val * 2^5 < 2^16; omega)
  rw [high,← least,← Nat.shiftLeft_eq m.val 5,Nat.shiftLeft_add_eq_or_of_lt (by omega : sh.val < 2^5)]

theorem mask5 : ((⟨(1#u16).bv <<< 5⟩ : Std.U16) - 1#u16) = ok 31#u16 ∧ Std.U16.wrapping_sub ⟨(1#u16).bv <<< 5⟩ 1#u16 = 31#u16 :=
  ⟨rfl,rfl⟩

theorem entry_shard (e : Std.U16) : (core.convert.num.FromUsizeU16.from (e &&& 31#u16)).val = e.val % 32 := by
  have : (core.convert.num.FromUsizeU16.from (e &&& 31#u16)).val = (e &&& 31#u16).val := by simp
  rw [this,UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod e.val 5

theorem entry_short (e : Std.U16) : (⟨e.bv >>> 5⟩ : Std.U16).val = e.val / 32 := by
  show (e.bv >>> 5).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  rfl

/-- Where a pass over the scan stands. -/
structure Walk {n : Std.Usize} (sec : ScanSec n) (st : List FragStage) (g : FragStage → Nat) (k : Nat) (w : InOrder n) : Prop where
  long : w.long = sec.long
  taken : w.taken.val = (longs st k).length
  in_off : w.in_off.val = startOf st k
  order : w.order = ⟨sec.order,k⟩
  next : ∀ s off, sec.offsets.val[s]? = some off → ∃ x, w.next.val[s]? = some x ∧ x.val = off.val + before g st s k

theorem walk_start {n : Std.Usize} (sec : ScanSec n) (st : List FragStage) (g : FragStage → Nat) :
    Gives (ScanSec.in_order sec) (Walk sec st g 0) := by
  unfold ScanSec.in_order
  refine Gives.step fun a first => Gives.ret ?_
  exact ⟨rfl,rfl,rfl,start_slice _ _ first,fun s off at_ => ⟨off,at_,rfl⟩⟩

theorem walk_next {n : Std.Usize} {sec : ScanSec n} {st : List FragStage} {g : FragStage → Nat} (good : GoodScan sec st g)
    {k : Nat} {w : InOrder n} (walk : Walk sec st g k w) :
    Gives (InOrder.Insts.CoreIterTraitsIteratorIteratorOrderedFrag.next w) fun r =>
      (st.length ≤ k → r.1 = none) ∧ ∀ f, st[k]? = some f → Walk sec st g (k+1) r.2 ∧
        ∃ o, r.1 = some o ∧ o.shard.val = g f ∧ o.in_off.val = startOf st k ∧ o.len = f.len ∧
          ∃ off, sec.offsets.val[g f]? = some off ∧ o.record.val = off.val + before g st (g f) k := by
  unfold InOrder.Insts.CoreIterTraitsIteratorIteratorOrderedFrag.next
  rw [walk.order]
  refine Gives.step fun x ran => ?_
  obtain ⟨keep,stop,go⟩ := next_element x ran
  obtain ⟨o,rest⟩ := x
  cases o with
  | none =>
    have ends : sec.order.val.length ≤ k := (stop rfl).1
    dsimp only [uncurry]
    simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]
    refine Gives.ret ⟨fun _ => rfl,fun f at_ => ?_⟩
    have := (List.getElem?_eq_some_iff.mp at_).1
    have := good.size
    omega
  | some e =>
    obtain ⟨here,fwd⟩ := go e rfl
    dsimp only at here fwd keep
    have lt : k < st.length := by
      have := (List.getElem?_eq_some_iff.mp here).1
      have := good.size
      omega
    obtain ⟨f,at_⟩ : ∃ f, st[k]? = some f := ⟨_,List.getElem?_eq_getElem lt⟩
    have low := good.shards f (List.mem_of_getElem? at_)
    obtain ⟨e',here',value⟩ := good.entry k f at_
    rw [here] at here'
    cases here'
    have shard : (core.convert.num.FromUsizeU16.from (e &&& 31#u16)).val = g f := by rw [entry_shard,value]; omega
    have short : (⟨e.bv >>> 5⟩ : Std.U16).val = min f.len.val 2047 := by rw [entry_short,value]; omega
    dsimp only [uncurry]
    simp only [core.option.Try.branch,lift,bind_ok,bits,order_long,(shl5 _).1,(shl5 _).2,(shr5 _).1,(shr5 _).2,mask5.1,mask5.2]
    generalize core.convert.num.FromUsizeU16.from (e &&& 31#u16) = sh at shard
    generalize (⟨e.bv >>> 5⟩ : Std.U16) = cut at short
    refine Gives.step fun i4 idx => ?_
    have idx := at_array i4 idx
    obtain ⟨off,r,start,off_,here_r,_,_⟩ := good.record k f at_
    obtain ⟨x,nx,vx⟩ := walk.next _ _ off_
    rw [shard,nx] at idx
    cases idx
    have inside := (List.getElem?_eq_some_iff.mp here_r).1
    have := good.records
    have := good.small
    obtain ⟨next,run,wraps,sum⟩ := Straight.plus32 i4 1#u32 (by scalar_tac)
    simp only [run,wraps,bind_ok]
    refine Gives.step fun a set_ => ?_
    obtain ⟨_,seta⟩ := set_array a set_
    refine Gives.step fun pair len_ => ?_
    obtain ⟨len,taken⟩ := pair
    have total := longs_grow st (Nat.succ_le_of_lt lt)
    have total_ := total
    have grown := longs_step at_
    have bound_ : (longs st (k+1)).length ≤ _ := total.length_le
    have whole := congrArg List.length good.long
    rw [List.length_map] at whole
    have both : len = f.len ∧ taken.val = (longs st (k+1)).length := by
      rw [show (longs st (k+1)).length = (longs st k).length + if 2047 ≤ f.len.val then 1 else 0 by
        rw [grown,List.length_append]; split <;> rfl]
      unfold ordered_len at len_
      simp only [order_long,bind_ok] at len_
      split at len_
      · rename_i yes
        have big : 2047 ≤ f.len.val := by
          have := congrArg UScalar.val yes
          rw [short] at this
          have : min f.len.val 2047 = 2047 := this
          omega
        obtain ⟨l,got_,len_⟩ := bound len_
        have got_ := at_slice l got_
        rw [walk.long,walk.taken] at got_
        have same : (sec.long.val.map fun l => (l.in_off.val,l.len.val))[(longs st k).length]? = some (l.in_off.val,l.len.val) := by
          rw [List.getElem?_map,got_]; rfl
        rw [good.long] at same
        obtain ⟨more,eq⟩ := total
        rw [← eq,grown,ite_eq_left big,List.append_assoc,List.getElem?_append_right (le_refl _)] at same
        simp only [Nat.sub_self,List.cons_append,List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at same
        obtain ⟨more',eq'⟩ := total_
        have := congrArg List.length eq'
        rw [grown,ite_eq_left big] at this
        simp only [List.length_append,List.length_cons,List.length_nil] at this
        have := sec.long.property
        rw [whole] at this
        obtain ⟨t1,run1,wraps1,sum1⟩ := Straight.plusSize w.taken 1#usize (by
          rw [walk.taken]
          have : (1#usize : Std.Usize).val = 1 := rfl
          omega)
        simp only [run1,wraps1,lift,bind_ok,ok.injEq,Prod.mk.injEq] at len_
        obtain ⟨rfl,rfl⟩ := len_
        exact ⟨(UScalar.eq_equiv _ _).mpr same.2.symm,by rw [sum1,walk.taken,ite_eq_left big]; rfl⟩
      · rename_i no
        have small : f.len.val < 2047 := by
          by_contra big
          apply no
          apply (UScalar.eq_equiv _ _).mpr
          rw [short]
          show min f.len.val 2047 = 2047
          omega
        simp only [lift,bind_ok,ok.injEq,Prod.mk.injEq] at len_
        obtain ⟨rfl,rfl⟩ := len_
        refine ⟨(UScalar.eq_equiv _ _).mpr ?_,by rw [walk.taken,ite_eq_right (by omega)]; rfl⟩
        have : (core.convert.num.FromU32U16.from cut).val = cut.val := by simp
        rw [this,short]
        omega
    obtain ⟨rfl,taken_⟩ := both
    have upto := start_mono st (Nat.succ_le_of_lt lt)
    rw [start_step at_] at upto
    have fits := good.total
    obtain ⟨t2,run2,wraps2,sum2⟩ := Straight.plus32 w.in_off f.len (by
      rw [walk.in_off]
      scalar_tac)
    dsimp only [uncurry]
    simp only [run2,wraps2,bind_ok]
    refine Gives.ret ⟨fun le => by omega,fun f' at' => ?_⟩
    rw [at_] at at'
    cases at'
    refine ⟨⟨walk.long,taken_,by dsimp only; rw [sum2,walk.in_off,start_step at_],?_,?_⟩,
      _,rfl,shard,walk.in_off,rfl,off,off_,by dsimp only; rw [small_size]; exact vx⟩
    · dsimp only
      cases rest
      simp_all
    · intro s o so
      obtain ⟨y,ny,vy⟩ := walk.next s o so
      dsimp only
      rw [seta,shard,List.getElem?_set]
      by_cases eq : g f = s
      · subst eq
        rw [off_] at so
        cases so
        rw [nx] at ny
        have := (List.getElem?_eq_some_iff.mp nx).1
        refine ⟨next,by simp [show g f < n.val by simpa using this],?_⟩
        rw [before_step at_,sum,vx]
        simp [Nat.add_assoc]
      · exact ⟨y,by simp [eq,ny],by rw [before_step at_,vy]; simp [eq]⟩

#print axioms walk_next
end bald_layout_bin_merge_dedup
