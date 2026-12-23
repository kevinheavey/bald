import ErrataWords

/-! The scans for both Cortex-A53 errata visit what a look at every offset finds, in order, for any code, range and closure. -/
open Aeneas Aeneas.Std Result ControlFlow bald_aarch64_errata ErrataWords
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false
namespace ErrataScan

def size (n : Nat) : Std.Usize := ⟨BitVec.ofNat _ n⟩

theorem size_of {v : Std.Usize} {n : Nat} (h : v.val = n) : size n = v := by
  refine UScalar.eq_of_val_eq ?_
  subst h
  exact Nat.mod_eq_of_lt v.bv.isLt

theorem size_val {n : Nat} (h : n ≤ Std.Usize.max) : (size n).val = n := by
  have : Std.Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by
    change _ = 2 ^ System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> simp [Std.Usize.max,Std.Usize.numBits,h]
  exact Nat.mod_eq_of_lt (by omega)

variable {F A : Type}

/-- Call the closure on each. -/
def calls (inst : core.ops.function.FnMut F A Unit) (f : F) (l : List A) : Result F :=
  l.foldlM (fun f a => do let (_,f) ← inst.call_mut f a; ok f) f

/-- The end of this many bytes from an offset. -/
private def upto {B : Type} (g : Nat → Option B) (a e : Nat) : List B := (List.range' a (e - a)).filterMap g

private theorem empty {B : Type} (g : Nat → Option B) {a e : Nat} (h : e ≤ a) : upto g a e = [] := by
  simp [upto,Nat.sub_eq_zero_of_le h]

private theorem one {B : Type} (g : Nat → Option B) {a e : Nat} (h : a < e) : upto g a e = (g a).toList ++ upto g (a + 1) e := by
  unfold upto
  rw [show e - a = (e - (a + 1)) + 1 by omega,List.range'_succ,List.filterMap_cons]
  cases g a <;> rfl

private theorem skip {B : Type} (g : Nat → Option B) (e : Nat) : ∀ (n a : Nat), (∀ k, a ≤ k → k < a + n → k < e → g k = none) → upto g a e = upto g (a + n) e := by
  intro n
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro a none_
    by_cases h : a < e
    · rw [one g h,none_ a (by omega) (by omega) h,ih (a + 1) (fun k low high => none_ k (by omega) (by omega)),show a + 1 + n = a + (n + 1) by omega]
      rfl
    · rw [empty g (by omega),empty g (by omega)]

/-- The pair of offsets to report for an ADRP at `off`, in code that ends at `e`. Only the last two words of a page matter. -/
def addressedAt (l : Bytes) (address e off : Nat) : Option (Std.Usize × Std.Usize) :=
  if ((address + off) % 4096 = 0xff8 ∨ (address + off) % 4096 = 0xffc) ∧ off + 12 ≤ e then
    if addressed (read l off) (read l (off + 4)) (read l (off + 8)) then some (size off,size (off + 8))
    else if off + 16 ≤ e ∧ ¬ branches (read l (off + 8)) ∧ addressed (read l off) (read l (off + 4)) (read l (off + 12)) then
      some (size off,size (off + 12))
    else none
  else none

/-- One turn of a loop that calls the closure at most once. -/
private theorem turn {X B : Type} {body : X → Result (ControlFlow X B)} {x : X} {m : Result F} {y : F → X} (h : body x = m >>= fun f => ok (.cont (y f))) :
    loop body x = m >>= fun f => loop body (y f) := by
  rw [loop.eq_def,h]
  refine (Std.bind_assoc _ _ _).trans (congrArg (Std.bind m) (funext fun f => ?_))
  exact Std.bind_ok _ _

private theorem least (e : Std.Usize) (bytes : Slice Std.U8) :
    ∃ m : Std.Usize, core.cmp.impls.OrdUsize.min e (Slice.len bytes) = m ∧ m.val = min e.val bytes.val.length := by
  refine ⟨_,rfl,?_⟩
  have len : (Slice.len bytes).val = bytes.val.length := by rw [Slice.len_val]
  simp only [core.cmp.impls.OrdUsize.min,UScalar.lt_equiv,len]
  split <;> omega

private theorem page (address : Std.U64) (off : Std.Usize) :
    (core.num.U64.wrapping_add address (UScalar.cast .U64 off) &&& 4095#u64).val = (address.val + off.val) % 4096 := by
  have w : off.val < 2 ^ 64 := Nat.lt_of_lt_of_le off.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; change System.Platform.numBits ≤ 64; omega))
  rw [UScalar.val_and]
  change (address.bv + off.bv.setWidth 64).toNat &&& (2 ^ 12 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_add,BitVec.toNat_setWidth]
  change (address.val + off.val % 2 ^ 64) % 2 ^ 64 % 2 ^ 12 = _
  rw [Nat.mod_eq_of_lt w,Nat.mod_mod_of_dvd _ (by decide)]

private theorem visited (inst : core.ops.function.FnMut F (Std.Usize × Std.Usize) Unit) (bytes : Slice Std.U8) (address : Std.U64) (e : Std.Usize)
    (inside : e.val ≤ bytes.val.length) (room : bytes.val.length + 4096 ≤ Std.Usize.max) : ∀ (n : Nat) (off : Std.Usize) (f : F),
    e.val - off.val ≤ n → (address.val + off.val) % 4 = 0 →
    visit_843419_loop inst bytes address f e off = calls inst f (upto (addressedAt bytes.val address.val e.val) off.val e.val) := by
  have c4 : (4#usize : Std.Usize).val = 4 := by simp
  have c8 : (8#usize : Std.Usize).val = 8 := by simp
  have c12 : (12#usize : Std.Usize).val = 12 := by simp
  have c16 : (16#usize : Std.Usize).val = 16 := by simp
  have cp : (4088#usize : Std.Usize).val = 4088 := by simp
  have cn : (4092#usize : Std.Usize).val = 4092 := by simp
  intro n
  induction n with
  | zero =>
    intro off f left _
    have no : ¬ off < e := by change ¬ off.val < e.val; omega
    rw [visit_843419_loop,loop.eq_def,empty _ (by omega)]
    simp only [visit_843419_loop.body,no,ite_false,bind_ok,bind_tc_ok]
    rfl
  | succ n ih =>
    intro off f left aligned
    by_cases more : off < e
    case neg =>
      have over : ¬ off.val < e.val := more
      rw [visit_843419_loop,loop.eq_def,empty _ (by omega)]
      simp only [visit_843419_loop.body,more,ite_false,bind_ok,bind_tc_ok]
      rfl
    have more' : off.val < e.val := more
    have pg := page address off
    -- The next of the last two words of a page.
    let q : Nat := (address.val + off.val) % 4096
    have qlt : q < 4096 := Nat.mod_lt _ (by decide)
    have casted : (UScalar.cast .Usize (core.num.U64.wrapping_add address (UScalar.cast .U64 off) &&& 4095#u64)).val = q := by
      have : q % 2 ^ UScalarTy.Usize.numBits = q := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le qlt (by
        have := System.Platform.numBits_eq
        change 4096 ≤ 2 ^ System.Platform.numBits
        rcases this with h | h <;> rw [h] <;> decide))
      rw [UScalar.cast_val_eq,pg]
      exact this
    -- The last pair of branches is the build without overflow checks.
    obtain ⟨off1,run1,run1',is1⟩ : ∃ off1 : Std.Usize, (if UScalar.cast .Usize (core.num.U64.wrapping_add address (UScalar.cast .U64 off) &&& 4095#u64) < 4088#usize then (do
          let i3 ← 4088#usize - UScalar.cast .Usize (core.num.U64.wrapping_add address (UScalar.cast .U64 off) &&& 4095#u64)
          off + i3)
        else ok off) = ok off1 ∧
        (if UScalar.cast .Usize (core.num.U64.wrapping_add address (UScalar.cast .U64 off) &&& 4095#u64) < 4088#usize then
          ok (Std.Usize.wrapping_add off (Std.Usize.wrapping_sub 4088#usize (UScalar.cast .Usize (core.num.U64.wrapping_add address (UScalar.cast .U64 off) &&& 4095#u64)))) else ok off) = ok off1 ∧
        off1.val = if q < 4088 then off.val + (4088 - q) else off.val := by
      have less : UScalar.cast .Usize (core.num.U64.wrapping_add address (UScalar.cast .U64 off) &&& 4095#u64) < 4088#usize ↔ q < 4088 := by
        change (UScalar.cast .Usize (core.num.U64.wrapping_add address (UScalar.cast .U64 off) &&& 4095#u64)).val < (4088#usize : Std.Usize).val ↔ _
        rw [casted,cp]
      by_cases h : q < 4088
      · obtain ⟨d,sub,wsub,isd⟩ := Straight.minusSize 4088#usize (UScalar.cast .Usize (core.num.U64.wrapping_add address (UScalar.cast .U64 off) &&& 4095#u64))
          (by rw [casted,cp]; omega)
        rw [casted,cp] at isd
        obtain ⟨z,add,wadd,isz⟩ := Straight.plusSize off d (by omega)
        exact ⟨z,by simp only [less.mpr h,ite_true,sub,add,bind_ok,bind_tc_ok],by rw [ite_eq_left (less.mpr h),wsub,wadd],by rw [ite_eq_left h]; omega⟩
      · exact ⟨off,by simp only [mt less.mp h,ite_false],by simp only [mt less.mp h,ite_false],by rw [ite_eq_right h]⟩
    have isq : q = (address.val + off.val) % 4096 := rfl
    have at1 : (address.val + off1.val) % 4096 = 4088 ∨ (address.val + off1.val) % 4096 = 4092 := by
      rw [is1]; split <;> omega
    have from1 : upto (addressedAt bytes.val address.val e.val) off.val e.val = upto (addressedAt bytes.val address.val e.val) off1.val e.val := by
      by_cases h : q < 4088
      · rw [ite_eq_left h] at is1
        rw [is1]
        refine skip _ _ _ _ fun k low high _ => ?_
        unfold addressedAt
        rw [ite_eq_right (by omega)]
      · rw [is1,ite_eq_right h]
    rw [from1]
    by_cases over : off1 ≥ e
    · have over' : off1.val ≥ e.val := over
      rw [visit_843419_loop,loop.eq_def,empty _ (by omega)]
      simp only [visit_843419_loop.body,more,ite_true,lift,run1,run1',over,bind_ok,bind_tc_ok]
      rfl
    have under : off1.val < e.val := Nat.lt_of_not_le over
    obtain ⟨d,sub,wsub,isd⟩ := Straight.minusSize e off1 (by omega)
    by_cases short : d < 12#usize
    · have short' : d.val < (12#usize : Std.Usize).val := short
      have none_ : upto (addressedAt bytes.val address.val e.val) off1.val e.val = [] := by
        rw [skip _ _ (e.val - off1.val) _ fun k low _ _ => ?_,empty _ (by omega)]
        unfold addressedAt
        rw [ite_eq_right (by omega)]
      rw [visit_843419_loop,loop.eq_def,none_]
      simp only [visit_843419_loop.body,more,ite_true,lift,run1,run1',over,ite_false,sub,wsub,short,bind_ok,bind_tc_ok]
      rfl
    have long : ¬ d.val < (12#usize : Std.Usize).val := short
    obtain ⟨p4,a4,w4,is4⟩ := Straight.plusSize off1 4#usize (by omega)
    obtain ⟨p8,a8,w8,is8⟩ := Straight.plusSize off1 8#usize (by omega)
    have r0 := word_exact bytes off1 (by omega)
    have r4 := word_exact bytes p4 (by omega)
    have r8 := word_exact bytes p8 (by omega)
    rw [is4,c4] at r4
    rw [is8,c8] at r8
    have again : (core.num.U64.wrapping_add address (UScalar.cast .U64 off1) &&& 4095#u64 = 4088#u64) ↔ (address.val + off1.val) % 4096 = 4088 := by
      rw [← page address off1]
      exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
    obtain ⟨i9,off2,sel,add2,wadd2,is2⟩ : ∃ i9 off2 : Std.Usize,
        (if core.num.U64.wrapping_add address (UScalar.cast .U64 off1) &&& 4095#u64 = 4088#u64 then ok 4#usize else ok 4092#usize) = ok i9 ∧
        off1 + i9 = ok off2 ∧ Std.Usize.wrapping_add off1 i9 = off2 ∧
        off2.val = if (address.val + off1.val) % 4096 = 4088 then off1.val + 4 else off1.val + 4092 := by
      by_cases h : (address.val + off1.val) % 4096 = 4088
      · obtain ⟨z,add,wadd,isz⟩ := Straight.plusSize off1 4#usize (by omega)
        exact ⟨_,z,ite_eq_left (again.mpr h),add,wadd,by rw [ite_eq_left h]; omega⟩
      · obtain ⟨z,add,wadd,isz⟩ := Straight.plusSize off1 4092#usize (by omega)
        exact ⟨_,z,ite_eq_right (mt again.mp h),add,wadd,by rw [ite_eq_right h]; omega⟩
    have rest : upto (addressedAt bytes.val address.val e.val) (off1.val + 1) e.val = upto (addressedAt bytes.val address.val e.val) off2.val e.val := by
      obtain ⟨m,ism⟩ : ∃ m, off2.val = off1.val + 1 + m := ⟨off2.val - (off1.val + 1),by rw [is2]; split <;> omega⟩
      rw [ism]
      refine skip _ _ _ _ fun k low high _ => ?_
      unfold addressedAt
      rw [← ism,is2] at high
      rw [ite_eq_right (by split at high <;> omega)]
    let found : Result F := match addressedAt bytes.val address.val e.val off1.val with
      | none => ok f
      | some h => do let (_,f) ← inst.call_mut f h; ok f
    have body : visit_843419_loop.body inst bytes address e f off = (do let f1 ← found; ok (cont (f1,off2))) := by
      have fits : e.val - off1.val = d.val := by omega
      have wide : d ≥ 16#usize ↔ off1.val + 16 ≤ e.val := by
        change (16#usize : Std.Usize).val ≤ d.val ↔ _
        rw [c16]; omega
      have valid : ((address.val + off1.val) % 4096 = 0xff8 ∨ (address.val + off1.val) % 4096 = 0xffc) ∧ off1.val + 12 ≤ e.val := ⟨at1,by omega⟩
      have s1 : size off1.val = off1 := size_of rfl
      have s8 : size (off1.val + 8) = p8 := size_of (by omega)
      simp only [found,addressedAt,valid,and_self,ite_true,s1,s8]
      simp only [visit_843419_loop.body,more,ite_true,lift,run1,run1',over,ite_false,sub,wsub,short,bind_ok,bind_tc_ok,r0,a4,w4,r4,a8,w8,r8,addressed_exact,sel,add2,wadd2]
      by_cases first : addressed (read bytes.val off1.val) (read bytes.val (off1.val + 4)) (read bytes.val (off1.val + 8)) = true
      · simp only [first,ite_true]
      simp only [first,Bool.false_eq_true,ite_false,wide]
      by_cases w : off1.val + 16 ≤ e.val
      case neg => simp only [w,false_and,ite_false,bind_tc_ok]
      obtain ⟨p12,a12,w12,is12⟩ := Straight.plusSize off1 12#usize (by omega)
      have r12 := word_exact bytes p12 (by omega)
      rw [is12,c12] at r12
      have s12 : size (off1.val + 12) = p12 := size_of (by omega)
      simp only [w,ite_true,true_and,branches_exact,a12,w12,r12,addressed_exact,s12,bind_ok,bind_tc_ok]
      by_cases b : branches (read bytes.val (off1.val + 8)) = true
      · simp only [b,ite_true,not_true,false_and,ite_false,bind_tc_ok]
      · by_cases c : addressed (read bytes.val off1.val) (read bytes.val (off1.val + 4)) (read bytes.val (off1.val + 12)) = true
        · simp only [b,c,Bool.false_eq_true,ite_false,ite_true,not_false_eq_true,and_self]
        · simp only [b,c,Bool.false_eq_true,ite_false,not_false_eq_true,and_false,bind_tc_ok]
    have fold : (addressedAt bytes.val address.val e.val off1.val).toList.foldlM (fun f a => do let (_,f) ← inst.call_mut f a; ok f) f = found := by
      simp only [found]
      cases addressedAt bytes.val address.val e.val off1.val with
      | none => rfl
      | some h => simp
    have on : off.val ≤ off1.val := by rw [is1]; split <;> omega
    rw [one _ under,rest,calls,List.foldlM_append,fold,visit_843419_loop,turn (y := fun f => (f,off2)) body]
    exact congrArg (found >>= ·) (funext fun f1 => ih off2 f1 (by rw [is2]; split <;> omega) (by rw [is2]; split <;> omega))

/-- The scan calls the closure for every offset that starts an erratum 843419 sequence, in order. -/
theorem scan_843419_exact (inst : core.ops.function.FnMut F (Std.Usize × Std.Usize) Unit) (bytes : Slice Std.U8) (address : Std.U64) (start e : Std.Usize) (f : F)
    (aligned : (address.val + start.val) % 4 = 0) (room : bytes.val.length + 4096 ≤ Std.Usize.max) :
    let stop := min e.val bytes.val.length
    visit_843419 inst bytes address start e f = calls inst f ((List.range' start.val (stop - start.val)).filterMap (addressedAt bytes.val address.val stop)) := by
  intro stop
  obtain ⟨m,run,is⟩ := least e bytes
  unfold visit_843419
  simp only [run,lift,bind_ok,bind_tc_ok]
  rw [visited inst bytes address m (by omega) room _ start f le_rfl aligned,is]
  rfl

/-- The multiply to move for a memory operation at `off`, in code from `start` to `e`. -/
def multipliedAt (l : Bytes) (start e off : Nat) : Option Std.Usize :=
  if (off - start) % 4 = 0 ∧ off + 8 ≤ e ∧ multiplied (read l off) (read l (off + 4)) then some (size (off + 4)) else none

private theorem hits (inst : core.ops.function.FnMut F Std.Usize Unit) (bytes : Slice Std.U8) (start : Std.Usize) (e : Nat) (inside : e ≤ bytes.val.length) :
    ∀ (l : List Std.Usize) (f : F), (∀ a ∈ l, start.val + a.val + 8 ≤ e) →
      visit_835769_loop inst l bytes start f = calls inst f (l.filterMap fun a => multipliedAt bytes.val start.val e (start.val + a.val)) := by
  have top := bytes.property
  have c4 : (4#usize : Std.Usize).val = 4 := by simp
  intro l
  induction l with
  | nil =>
    intro f _
    rw [visit_835769_loop,loop.eq_def]
    simp only [visit_835769_loop.body,memchr_1.memchr.Memchr.Insts.CoreIterTraitsIteratorIteratorUsize.next,List.head?_nil,bind_ok,bind_tc_ok,uncurry]
    rfl
  | cons a l ih =>
    intro f fits
    have fit := fits a List.mem_cons_self
    obtain ⟨p,ap,wp,isp⟩ := Straight.plusSize start a (by omega)
    obtain ⟨r,rem,isr⟩ : ∃ r : Std.Usize, a % 4#usize = ok r ∧ r.val = a.val % 4 := by
      obtain ⟨r,run,is⟩ := Straight.result (Std.Usize.rem_spec a (y := 4#usize) (by simp))
      exact ⟨r,run,by rw [is]; simp⟩
    have zero : r = 0#usize ↔ a.val % 4 = 0 := by rw [← isr]; exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
    obtain ⟨p4,a4,w4,is4⟩ := Straight.plusSize p 4#usize (by omega)
    have r0 := word_exact bytes p (by omega)
    have r4 := word_exact bytes p4 (by omega)
    rw [is4,c4,isp] at r4
    rw [isp] at r0
    have s4 : size (start.val + a.val + 4) = p4 := size_of (by omega)
    let g := multipliedAt bytes.val start.val e (start.val + a.val)
    let found : Result F := match g with
      | none => ok f
      | some h => do let (_,f) ← inst.call_mut f h; ok f
    let y : F → memchr_1.memchr.Memchr × F := fun f1 => (l,f1)
    have body : visit_835769_loop.body inst bytes start (a :: l) f = Std.bind found (fun f1 => ok (cont (y f1))) := by
      simp only [found,g,multipliedAt,Nat.add_sub_cancel_left,fit,s4,true_and]
      simp only [visit_835769_loop.body,memchr_1.memchr.Memchr.Insts.CoreIterTraitsIteratorIteratorUsize.next,List.head?_cons,List.tail_cons,
        bind_ok,bind_tc_ok,uncurry,ap,wp,rem,lift,zero]
      by_cases h : a.val % 4 = 0
      case neg =>
        simp only [h,false_and,ite_false,bind_tc_ok]
        exact (Std.bind_ok f (fun f1 => ok (cont (y f1)))).symm
      simp only [h,ite_true,true_and,r0,a4,w4,r4,multiplied_exact,bind_ok,bind_tc_ok]
      by_cases m : multiplied (read bytes.val (start.val + a.val)) (read bytes.val (start.val + a.val + 4)) = true
      · simp only [m,ite_true]
        refine Eq.trans ?_ (Std.bind_assoc (inst.call_mut f p4) (fun x => ok x.2) (fun f1 => ok (cont (y f1)))).symm
        exact congrArg (Std.bind (inst.call_mut f p4)) (funext fun x => (Std.bind_ok x.2 (fun f1 => ok (cont (y f1)))).symm)
      · simp only [m,Bool.false_eq_true,ite_false,bind_tc_ok]
        exact (Std.bind_ok f (fun f1 => ok (cont (y f1)))).symm
    have fold : g.toList.foldlM (fun f a => do let (_,f) ← inst.call_mut f a; ok f) f = found := by
      simp only [found]
      cases g with
      | none => rfl
      | some h => simp
    have split_ : (a :: l).filterMap (fun a => multipliedAt bytes.val start.val e (start.val + a.val)) =
        g.toList ++ l.filterMap (fun a => multipliedAt bytes.val start.val e (start.val + a.val)) := by
      simp only [List.filterMap_cons,g]
      cases multipliedAt bytes.val start.val e (start.val + a.val) <;> rfl
    rw [split_,calls,List.foldlM_append,fold,visit_835769_loop,turn (y := y) body]
    exact congrArg (found >>= ·) (funext fun f1 => ih f1 fun b hb => fits b (List.mem_cons_of_mem _ hb))

private theorem top_byte {l : Bytes} {k : Nat} (room : k + 4 ≤ l.length) (h : LeFields.word l k / 16777216 = 0x9b) : l[k + 3]? = some 0x9b#u8 := by
  have four : ((l.drop k).take 4).length = 4 := by simp; omega
  have last : ((l.drop k).take 4)[3]? = l[k + 3]? := by rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop]
  rw [← last]
  unfold LeFields.word at h
  generalize (l.drop k).take 4 = w at four h
  match w,four with
  | [a,b,c,d],_ =>
    simp only [Stub.unsigned] at h
    have := a.hBounds
    have a_ : a.val < 256 := a.bv.isLt
    have b_ : b.val < 256 := b.bv.isLt
    have c_ : c.val < 256 := c.bv.isLt
    have : d = 0x9b#u8 := UScalar.eq_of_val_eq (by change d.val = 155; omega)
    simp [this]

/-- The scan calls the closure for every multiply that erratum 835769 affects, in order. The search for its last byte skips none. -/
theorem scan_835769_exact (inst : core.ops.function.FnMut F Std.Usize Unit) (bytes : Slice Std.U8) (start e : Std.Usize) (f : F) :
    let stop := min e.val bytes.val.length
    visit_835769 inst bytes start e f = calls inst f ((List.range' start.val (stop - start.val)).filterMap (multipliedAt bytes.val start.val stop)) := by
  intro stop
  have top := bytes.property
  obtain ⟨m,run,is⟩ := least e bytes
  change m.val = stop at is
  have inside : stop ≤ bytes.val.length := Nat.min_le_right _ _
  have left : (core.num.Usize.saturating_sub m start).val = stop - start.val := by
    have : m.val < 2 ^ UScalarTy.Usize.numBits := m.bv.isLt
    change Max.max 0 (m.val - start.val) % 2 ^ UScalarTy.Usize.numBits = _
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have eight : (8#usize : Std.Usize).val = 8 := by simp
  have seven : (7#usize : Std.Usize).val = 7 := by simp
  have short : core.num.Usize.saturating_sub m start < 8#usize ↔ stop - start.val < 8 := by
    change (core.num.Usize.saturating_sub m start).val < (8#usize : Std.Usize).val ↔ _
    rw [left,eight]
  unfold visit_835769
  simp only [run,lift,bind_ok,bind_tc_ok,short]
  by_cases h : stop - start.val < 8
  · have none_ : (List.range' start.val (stop - start.val)).filterMap (multipliedAt bytes.val start.val stop) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro k hk
      obtain ⟨i,_,rfl⟩ := List.mem_range'.mp hk
      unfold multipliedAt
      rw [ite_eq_right (by omega)]
    simp only [h,ite_true,none_]
    rfl
  obtain ⟨p,add,wadd,isp⟩ := Straight.plusSize start 7#usize (by omega)
  obtain ⟨s,cut,iss⟩ := Stub.middle bytes p m (by omega) (by omega)
  have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes ⟨p,m⟩ = ok s := cut
  have long : s.val.length = stop - start.val - 7 := by rw [iss]; simp; omega
  simp only [h,ite_false,add,wadd,cut,bind_ok,bind_tc_ok,memchr_1.memchr.memchr_iter]
  rw [hits inst bytes start stop inside]
  · congr 1
    rw [List.filterMap_filterMap,long,List.range'_eq_map_range,List.filterMap_map,
      show stop - start.val = stop - start.val - 7 + 7 by omega,List.range_add,List.filterMap_append,Nat.add_sub_cancel]
    have tail : ((List.range 7).map (stop - start.val - 7 + ·)).filterMap (multipliedAt bytes.val start.val stop ∘ fun x => start.val + x) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro k hk
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
      change multipliedAt _ _ _ (start.val + (stop - start.val - 7 + i)) = none
      unfold multipliedAt
      rw [ite_eq_right (by omega)]
    rw [tail,List.append_nil]
    refine List.filterMap_congr fun i hi => ?_
    have hi := List.mem_range.mp hi
    have val : (size i).val = i := size_val (by omega)
    change _ = multipliedAt bytes.val start.val stop (start.val + i)
    by_cases here : s.val[i]? = some 155#u8
    · rw [ite_eq_left here]
      change multipliedAt _ _ _ (start.val + (size i).val) = _
      rw [val]
    · rw [ite_eq_right here]
      unfold multipliedAt
      refine (ite_eq_right fun ⟨_,fits,found⟩ => here ?_).symm
      have := multiplied_top found
      rw [read_val] at this
      have byte := top_byte (by omega) this
      rw [iss,List.getElem?_take_of_lt (by omega),List.getElem?_drop,← byte]
      congr 1
      omega
  · intro a ha
    obtain ⟨i,hi,here⟩ := List.mem_filterMap.mp ha
    split at here
    · obtain rfl := Option.some.inj here
      have := List.mem_range.mp hi
      have val : (size i).val = i := size_val (by omega)
      change start.val + (size i).val + 8 ≤ stop
      omega
    · cases here

#print axioms scan_843419_exact
#print axioms scan_835769_exact

end ErrataScan
