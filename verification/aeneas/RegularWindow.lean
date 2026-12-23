import Straight
import WindowGaps
import InputPatchSpans

/-! Regular windows are kept as a start, a stride and a count whose top bit gives the width. -/
open Aeneas Aeneas.Std Result bald_input_patch_spans bald_input_patch_spans.union WindowGaps
namespace RegularWindow
set_option linter.unusedSimpArgs false

/-- The windows that a view gives, by index. -/
def Shows (v : WindowView) (l : Windows) : Prop :=
  (∃ n, WindowView.len v = ok n ∧ n.val = l.length) ∧
  ∀ i : Std.Usize, ∃ o, WindowView.get v i = ok o ∧ (o.map fun w => (w.start.val,w.end.val)) = l[i.val]?

/-- `count` windows of `width` bytes, `stride` apart. -/
def regular (first stride count width : Nat) : Windows := (List.range count).map fun i => (first + i * stride,first + i * stride + width)

def half : Nat := 2 ^ (System.Platform.numBits - 1)

theorem half_twice : Std.Usize.max + 1 = 2 * half := by
  unfold half
  rcases System.Platform.numBits_eq with h | h <;> simp [Std.Usize.max,Std.Usize.numBits,h]

theorem flag : ∃ f, FOUR_BYTE = ok f ∧ f.val = half := by
  have bits : core.num.Usize.BITS.val = System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [core.num.Usize.BITS,h]
  have pos := System.Platform.numBits_pos
  have small : System.Platform.numBits ≤ 64 := by rcases System.Platform.numBits_eq with h | h <;> omega
  obtain ⟨i,sub,_,iv⟩ := Straight.minus32 core.num.Usize.BITS 1#u32 (by rw [bits]; exact pos)
  have iv : i.val = System.Platform.numBits - 1 := by rw [iv,bits]; rfl
  have run := Straight.shlBy 1#usize i (by change i.val < System.Platform.numBits; omega)
  refine ⟨⟨(1#usize : Std.Usize).bv <<< i.val⟩,?_,?_⟩
  · unfold FOUR_BYTE
    simp only [sub,bind_ok]
    exact run
  · change ((1#usize : Std.Usize).bv <<< i.val).toNat = half
    rw [BitVec.toNat_shiftLeft,iv]
    change 1 <<< (System.Platform.numBits - 1) % 2 ^ System.Platform.numBits = _
    rw [Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem test (c f : Std.Usize) (h : f.val = half) : c &&& f = 0#usize ↔ c.val < half := by
  have v : (c &&& f).val = (c.val.testBit (System.Platform.numBits - 1)).toNat * half := by
    rw [UScalar.val_and,h]; exact Nat.and_two_pow _ _
  have two := half_twice
  have top : c.val ≤ Std.Usize.max := by scalar_tac
  have bit : c.val.testBit (System.Platform.numBits - 1) = decide (half ≤ c.val) := by
    by_cases d : half ≤ c.val
    · rw [decide_eq_true d]
      have : c.val = 2 ^ (System.Platform.numBits - 1) + (c.val - half) := by unfold half at d ⊢; omega
      rw [this,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (show c.val - half < 2 ^ (System.Platform.numBits - 1) by change _ < half; omega)]
      rfl
    · rw [decide_eq_false d]; exact Nat.testBit_lt_two_pow (Nat.lt_of_not_le d)
  have pos : 0 < half := Nat.two_pow_pos _
  constructor
  · intro e
    by_contra d
    rw [bit,decide_eq_true (by omega),e] at v
    change 0 = 1 * half at v; omega
  · intro d
    apply UScalar.eq_of_val_eq
    rw [v,bit,decide_eq_false (by omega)]
    change 0 * half = 0; omega

theorem number (c f : Std.Usize) (h : f.val = half) : (c &&& ~~~f).val = c.val % half := by
  have v : (~~~f).val = half - 1 := by
    have two := half_twice
    change (~~~f.bv).toNat = _
    rw [BitVec.toNat_not]
    change 2 ^ System.Platform.numBits - 1 - f.val = _
    have : 2 ^ System.Platform.numBits = Std.Usize.max + 1 := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Std.Usize.max,Std.Usize.numBits,h]
    rw [h]; omega
  rw [UScalar.val_and,v]; exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem join (c f : Std.Usize) (h : f.val = half) (small : c.val < half) : (c ||| f).val = c.val + half := by
  rw [UScalar.val_or,h,Nat.or_comm]
  have := Nat.two_pow_add_eq_or_of_lt (i := System.Platform.numBits - 1) small 1
  rw [Nat.mul_one] at this
  change _ = c.val + 2 ^ (System.Platform.numBits - 1)
  rw [Nat.add_comm,this]; rfl

theorem regular_ordered (len first stride width : Nat) (n s : Nat) (at_ : Nat) (apart : width ≤ stride) (start : at_ ≤ first + s * stride)
    (fits : first + (s + n) * stride + width ≤ len) :
    Ordered len at_ ((List.range' s (n + 1)).map fun i => (first + i * stride,first + i * stride + width)) := by
  induction n generalizing s at_ with
  | zero => simp only [List.range'_succ,List.map_cons,List.range'_zero,List.map_nil,Ordered]; rw [Nat.add_zero] at fits; omega
  | succ n ih =>
    rw [List.range'_succ,List.map_cons]
    refine ⟨start,by dsimp only; omega,ih (s + 1) _ ?_ (by rw [show s + 1 + n = s + (n + 1) by omega]; exact fits)⟩
    dsimp only; rw [Nat.add_mul]; omega

/-- A view of well-placed windows gives each of them without overflow. -/
theorem shows (r : RegularWindows) (width len : Nat) (w : width = if r.count.val < half then 8 else 4) (pos : 0 < r.count.val % half)
    (fits : r.first.val + (r.count.val % half - 1) * r.stride.val + width ≤ len) (top : len ≤ Std.Usize.max) :
    Shows (.Regular r) (regular r.first.val r.stride.val (r.count.val % half) width) := by
  obtain ⟨f,flagged,fv⟩ := flag
  have num := number r.count f fv
  refine ⟨⟨r.count &&& ~~~f,by simp only [WindowView.len,flagged,bind_ok,lift],by rw [num]; simp [regular]⟩,fun i => ?_⟩
  unfold WindowView.get
  simp only [flagged,bind_ok,lift]
  by_cases h : i.val < r.count.val % half
  · have lt : i < (r.count &&& ~~~f) := by change i.val < _; rw [num]; exact h
    have le : i.val * r.stride.val ≤ (r.count.val % half - 1) * r.stride.val := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨a,mul,wmul,av⟩ := Straight.timesSize i r.stride (by omega)
    obtain ⟨b,add,wadd,bv⟩ := Straight.plusSize r.first a (by omega)
    obtain ⟨k,wide,kv⟩ : ∃ k, RegularWindows.width r = ok k ∧ k.val = width := by
      unfold RegularWindows.width
      simp only [flagged,bind_ok,lift]
      by_cases c : r.count &&& f = 0#usize
      · exact ⟨_,ite_eq_left c,by rw [w,ite_eq_left ((test _ _ fv).mp c)]; rfl⟩
      · exact ⟨_,ite_eq_right c,by rw [w,ite_eq_right (mt (test _ _ fv).mpr c)]; rfl⟩
    obtain ⟨d,add',wadd',dv⟩ := Straight.plusSize b k (by omega)
    refine ⟨some ⟨b,d⟩,?_,?_⟩
    · simp only [core.bool.Bool.then,lt,decide_true,ite_true,WindowView.get.closure.Insts.CoreOpsFunctionFnOnceTuplePatchWindow.call_once,uncurry,
        mul,wmul,add,wadd,wide,add',wadd',bind_ok,bind_tc_ok,lift]
    · simp [regular,h]; omega
  · have ge : ¬ i < (r.count &&& ~~~f) := by change ¬ i.val < _; rw [num]; exact h
    refine ⟨none,by simp only [core.bool.Bool.then,ge,decide_false,Bool.false_eq_true,ite_false],?_⟩
    simp [regular]; omega

/-- Windows are accepted exactly if they are 4 or 8 bytes wide, do not overlap and end by `len`. The view then gives each of them,
in order and inside the buffer. -/
theorem with_width_exact (first stride count width len : Std.Usize) :
    ∃ o, RegularWindows.with_width first stride count width len = ok o ∧
      (o.isSome = true ↔ (width.val = 4 ∨ width.val = 8) ∧ width.val ≤ stride.val ∧ 0 < count.val ∧
        first.val + (count.val - 1) * stride.val + width.val ≤ len.val) ∧
      ∀ r, o = some r → ∃ v, RegularWindows.view r = ok v ∧ Shows v (regular first.val stride.val count.val width.val) ∧
        Ordered len.val 0 (regular first.val stride.val count.val width.val) := by
  let Fits := (width.val = 4 ∨ width.val = 8) ∧ width.val ≤ stride.val ∧ 0 < count.val ∧
        first.val + (count.val - 1) * stride.val + width.val ≤ len.val
  have top : len.val ≤ Std.Usize.max := by scalar_tac
  have two := half_twice
  have none_ {m : Result (Option RegularWindows)} (run : m = ok none) (no : ¬ Fits) : ∃ o, m = ok o ∧ (o.isSome = true ↔ Fits) ∧
      ∀ r, o = some r → ∃ v, RegularWindows.view r = ok v ∧ Shows v (regular first.val stride.val count.val width.val) ∧
        Ordered len.val 0 (regular first.val stride.val count.val width.val) :=
    ⟨none,run,⟨fun h => by simp at h,fun h => absurd h no⟩,fun _ h => by simp at h⟩
  obtain ⟨f,flagged,fv⟩ := flag
  unfold RegularWindows.with_width
  obtain ⟨b,wide,bv⟩ : ∃ b : Bool, (match width.val with
      | 4 => ok true
      | 8 => ok true
      | _ => ok false) = ok b ∧ (b = true ↔ width.val = 4 ∨ width.val = 8) := by
    split
    · rename_i h; exact ⟨true,rfl,by simp [h]⟩
    · rename_i h; exact ⟨true,rfl,by simp [h]⟩
    · rename_i h g; exact ⟨false,rfl,by simp; exact ⟨h,g⟩⟩
  change ∃ o, (Std.bind (match width.val with
      | 4 => ok true
      | 8 => ok true
      | _ => ok false) _) = ok o ∧ _
  simp only [wide,bind_ok]
  cases b with
  | false => exact none_ (by simp only [Bool.false_eq_true,ite_false]) fun h => by have := bv.mpr h.1; simp at this
  | true =>
  have wv := bv.mp rfl
  simp only [ite_true,flagged,bind_ok,lift]
  by_cases c1 : count &&& f = 0#usize
  swap
  · refine none_ (ite_eq_left (bne_iff_ne.mpr c1)) fun ⟨_,s,p,h⟩ => ?_
    have big := mt (test _ _ fv).mpr c1
    have : (count.val - 1) * 4 ≤ (count.val - 1) * stride.val := Nat.mul_le_mul_left _ (by omega)
    have pos : 0 < half := Nat.two_pow_pos _
    omega
  have small := (test _ _ fv).mp c1
  rw [ite_eq_right (by simp [c1])]
  by_cases c2 : stride.val < width.val
  · exact none_ (ite_eq_left (show stride < width from c2)) fun ⟨_,s,_⟩ => by omega
  rw [ite_eq_right (show ¬ stride < width from c2)]
  have spec := Std.Usize.checked_sub_bv_spec count 1#usize
  have one : (1#usize : Std.Usize).val = 1 := rfl
  cases sub : Std.Usize.checked_sub count 1#usize with
  | none =>
    rw [sub] at spec
    have spec : count.val < (1#usize : Std.Usize).val := spec
    exact none_ (by simp only [core.option.Try.branch,bind_ok,core.option.FromResidual.from_residual]) fun ⟨_,_,p,_⟩ => by omega
  | some last =>
  rw [sub] at spec
  have lv : last.val = count.val - 1 := by have := spec.1; have := spec.2.1; omega
  have pos : 0 < count.val := by have := spec.1; omega
  simp only [core.option.Try.branch,bind_ok]
  have spec := Std.Usize.checked_mul_bv_spec stride last
  cases mul : Std.Usize.checked_mul stride last with
  | none =>
    rw [mul] at spec
    have spec : Std.Usize.max < stride.val * last.val := spec
    rw [lv,Nat.mul_comm] at spec
    exact none_ (by simp only [core.option.Try.branch,bind_ok,core.option.FromResidual.from_residual]) fun ⟨_,_,_,h⟩ => by omega
  | some span =>
  rw [mul] at spec
  have sv : span.val = (count.val - 1) * stride.val := by rw [spec.2.1,lv,Nat.mul_comm]
  simp only [core.option.Try.branch,bind_ok]
  have spec := Std.Usize.checked_add_bv_spec first span
  cases add : Std.Usize.checked_add first span with
  | none =>
    rw [add] at spec
    have spec : first.val + span.val > Std.Usize.max := spec
    exact none_ (by simp only [core.option.Try.branch,bind_ok,core.option.FromResidual.from_residual]) fun ⟨_,_,_,h⟩ => by omega
  | some start =>
  rw [add] at spec
  have tv := spec.2.1
  simp only [core.option.Try.branch,bind_ok]
  have spec := Std.Usize.checked_add_bv_spec start width
  cases add' : Std.Usize.checked_add start width with
  | none =>
    rw [add'] at spec
    have spec : start.val + width.val > Std.Usize.max := spec
    exact none_ (by simp only [core.option.Try.branch,bind_ok,core.option.FromResidual.from_residual]) fun ⟨_,_,_,h⟩ => by omega
  | some stop =>
  rw [add'] at spec
  have pv := spec.2.1
  simp only [core.option.Try.branch,bind_ok]
  by_cases c3 : stop.val > len.val
  · exact none_ (ite_eq_left (show stop > len from c3)) fun ⟨_,_,_,h⟩ => by omega
  rw [ite_eq_right (show ¬ stop > len from c3)]
  have fits : Fits := ⟨wv,by omega,pos,by omega⟩
  obtain ⟨m,mask,mv⟩ : ∃ m : Std.Usize, (if width = 4#usize then ok f else ok 0#usize) = ok m ∧
      (count ||| m).val % half = count.val ∧ width.val = if (count ||| m).val < half then 8 else 4 := by
    by_cases four : width = 4#usize
    · refine ⟨f,ite_eq_left four,?_,?_⟩ <;> rw [join _ _ fv small]
      · rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt small
      · rw [ite_eq_right (by omega),four]; rfl
    · have zero : (count ||| 0#usize).val = count.val := by rw [UScalar.val_or]; exact Nat.or_zero _
      refine ⟨0#usize,ite_eq_right four,?_,?_⟩ <;> rw [zero]
      · exact Nat.mod_eq_of_lt small
      · rw [ite_eq_left small]; exact wv.resolve_left fun h => four (UScalar.eq_of_val_eq h)
  refine ⟨some ⟨first,stride,count ||| m⟩,by simp only [mask,bind_ok],⟨fun _ => fits,fun _ => rfl⟩,fun r e => ?_⟩
  obtain rfl := Option.some.inj e
  refine ⟨_,rfl,?_,?_⟩
  · have := shows ⟨first,stride,count ||| m⟩ width.val len.val mv.2 (by change 0 < (count ||| m).val % half; rw [mv.1]; exact pos)
      (by change first.val + ((count ||| m).val % half - 1) * stride.val + _ ≤ _; rw [mv.1]; exact fits.2.2.2) top
    change Shows _ (regular first.val stride.val ((count ||| m).val % half) width.val) at this
    rwa [mv.1] at this
  · obtain ⟨n,e⟩ : ∃ n, count.val = n + 1 := ⟨count.val - 1,by omega⟩
    unfold regular
    rw [e,List.range_eq_range']
    exact regular_ordered len.val first.val stride.val width.val n 0 0 fits.2.1 (Nat.zero_le _) (by
      have := fits.2.2.2; rw [e] at this; simpa using this)

#print axioms with_width_exact

end RegularWindow
