import Straight
import OutputEhReloc
import LinkLayoutCore

/-! The value that a relocated field of `.eh_frame` gets is the one the reference gives it. -/
open Aeneas Aeneas.Std Result bald_output_eh_reloc
namespace FrameField
open LinkLayout

/-- The reference's form of a field, and whether its value is relative to its place. -/
def form : EhReloc → Option (Form × Bool)
  | .Abs64 => some (.wide,false)
  | .Pc64 => some (.wide,true)
  | .Pc32 => some (.signed,true)
  | .Pc16 => some (.rel16,true)
  | .Unsigned32 => some (.unsigned,false)
  | .Abs32S => some (.signed,false)
  | .Abs16 => some (.bits16,false)
  | _ => none

/-- `symbol + addend`, less the place for a relative field. -/
def expression (rel : Bool) (symbol : Std.U64) (addend : Std.I64) (place : Std.U64) : Int :=
  (symbol.val : Int) + addend.val - if rel then (place.val : Int) else 0

/-- Bald checks absolute 32-bit and 64-bit sums before they wrap. The reference wraps them. -/
def Whole (k : EhReloc) (symbol : Std.U64) (addend : Std.I64) : Prop :=
  match k with
  | .Abs64 | .Unsigned32 => 0 ≤ (symbol.val : Int)+addend.val ∧ (symbol.val : Int)+addend.val < 2^64
  | _ => True

instance (k : EhReloc) (symbol : Std.U64) (addend : Std.I64) : Decidable (Whole k symbol addend) := by
  unfold Whole
  split <;> infer_instance

/-- `d` is `x` modulo 2^64. -/
def Wraps (d : Std.U64) (x : Int) : Prop := (d.val : Int) = x % modulus

theorem wraps_int {d : Std.U64} {x : Int} (h : Wraps d x) : (UScalar.hcast .I64 d : Std.I64).val = signed64 x := by
  have small : d.val < 2^64 := d.bv.isLt
  change (d.bv.setWidth 64).toInt = _
  rw [BitVec.setWidth_eq,BitVec.toInt_eq_toNat_cond]
  change (if 2*d.val < 2^64 then (d.val : Int) else (d.val : Int)-((2^64 : Nat) : Int)) = _
  unfold Wraps modulus at h
  unfold signed64 modulus
  split <;> split <;> omega

theorem wraps_sum (s : Std.U64) (a : Std.I64) (x : Int) (is : x = (s.val : Int)+a.val) :
    Wraps (U64.wrapping_add_signed s a) x := by
  subst is
  unfold Wraps
  rw [U64.wrapping_add_signed,UScalar.wrapping_add_signed_val_eq]
  have size : UScalar.size .U64 = 18446744073709551616 := by simp [Std.U64.size,Std.U64.numBits]
  rw [size]
  unfold modulus
  omega

theorem wraps_less {d p : Std.U64} {x : Int} (h : Wraps d x) : Wraps (core.num.U64.wrapping_sub d p) (x-p.val) := by
  have hp : p.val < 2^64 := p.bv.isLt
  have is : (core.num.U64.wrapping_sub d p).val = (2^64-p.val+d.val) % 2^64 := by
    change (d.bv-p.bv).toNat = _
    rw [BitVec.toNat_sub]; rfl
  unfold Wraps modulus at *
  rw [is]
  omega

theorem signed_word {d : Std.U64} {x : Int} (h : Wraps d x) :
    ∃ r, bald_binary_write.signed32 (UScalar.hcast .I64 d) = ok r ∧
      r.map (·.val) = if Form.signed.admit x then some (Form.signed.bits x) else none := by
  have i := wraps_int h
  by_cases fits : -2^31 ≤ (UScalar.hcast .I64 d : Std.I64).val ∧ (UScalar.hcast .I64 d : Std.I64).val < 2^31
  · refine ⟨some (IScalar.hcast .U32 (Std.I32.ofIntCore (UScalar.hcast .I64 d : Std.I64).val fits)),?_,?_⟩
    · simp only [bald_binary_write.signed32,core.convert.num.TryFromI32I64.try_from]
      rw [dite_eq_left fits]
      simp only [bind_ok,bind_tc_ok,core.result.Result.ok,core.option.Option.map,
        bald_binary_write.signed32.closure.Insts.CoreOpsFunctionFnOnceTupleI32U32.call_once]
    · rw [ite_eq_left (by simp only [Form.admit]; rw [← i]; simpa using fits)]
      simp only [Option.map_some,Option.some.injEq]
      change ((BitVec.ofInt 32 (UScalar.hcast .I64 d : Std.I64).val).signExtend 32).toNat = _
      rw [i,BitVec.signExtend_eq,BitVec.toNat_ofInt]
      change ((signed64 x) % (4294967296 : Int)).toNat = (x % (4294967296 : Int)).toNat
      unfold signed64 modulus
      split <;> omega
  · refine ⟨none,?_,?_⟩
    · simp only [bald_binary_write.signed32,core.convert.num.TryFromI32I64.try_from]
      rw [dite_eq_right fits]
      simp only [bind_ok,core.result.Result.ok,core.option.Option.map]
    · rw [ite_eq_right (by simp only [Form.admit]; rw [← i]; simpa using fits)]
      rfl

theorem unsigned_word {d : Std.U64} {x : Int} (h : Wraps d x) :
    ∃ r, bald_binary_write.unsigned32 d = ok r ∧
      r.map (·.val) = if Form.unsigned.admit x then some (Form.unsigned.bits x) else none := by
  obtain ⟨r,run,small,large⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec d)
  unfold Wraps modulus at h
  have top : Std.U32.max = 4294967295 := by simp [Std.U32.max,Std.U32.numBits]
  by_cases fits : d.val ≤ Std.U32.max
  · obtain ⟨v,rfl,is⟩ := small fits
    refine ⟨some v,by simp only [bald_binary_write.unsigned32,run,bind_ok,core.result.Result.ok],?_⟩
    rw [ite_eq_left (by simp only [Form.admit,modulus]; exact decide_eq_true (by omega))]
    simp only [Option.map_some,Option.some.injEq,is]
    change _ = (x % (4294967296 : Int)).toNat
    omega
  · obtain ⟨e,rfl⟩ := large (by omega)
    refine ⟨none,by simp only [bald_binary_write.unsigned32,run,bind_ok,core.result.Result.ok],?_⟩
    rw [ite_eq_right (by simp only [Form.admit,modulus]; rw [decide_eq_true_eq]; omega)]
    rfl

theorem widened {o : Option Std.U32} {n : Option Nat} (h : o.map (·.val) = n) :
    ∃ r, word o = ok r ∧ r.map (·.val) = n := by
  subst h
  cases o with
  | none => exact ⟨none,by simp only [word,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok],rfl⟩
  | some v => exact ⟨some (core.convert.num.FromU64U32.from v),by simp only [word,lift,core.option.Try.branch,bind_ok],by simp⟩

theorem half_word {d : Std.U64} {x : Int} (h : Wraps d x) (low high : Std.I64) (f : Form)
    (admit : f.admit x = decide (low.val ≤ signed64 x ∧ signed64 x < high.val)) (bits : f.bits x = (x % 65536).toNat) :
    ∃ r, half (UScalar.hcast .I64 d) low high = ok r ∧ r.map (·.val) = if f.admit x then some (f.bits x) else none := by
  have i := wraps_int h
  have small : d.val < 2^64 := d.bv.isLt
  unfold half
  by_cases a : low.val ≤ signed64 x
  · rw [ite_eq_left (show low ≤ _ by change low.val ≤ (UScalar.hcast .I64 d : Std.I64).val; rw [i]; exact a)]
    by_cases b : signed64 x < high.val
    · rw [ite_eq_left (show _ < high by change (UScalar.hcast .I64 d : Std.I64).val < high.val; rw [i]; exact b)]
      refine ⟨some (IScalar.hcast .U64 (UScalar.hcast .I64 d : Std.I64) &&& 65535#u64),by simp only [lift,bind_ok],?_⟩
      rw [admit,ite_eq_left (by simpa using ⟨a,b⟩),bits]
      simp only [Option.map_some,Option.some.injEq]
      change ((d.bv.setWidth 64).signExtend 64).toNat &&& 65535 = _
      rw [BitVec.signExtend_eq,BitVec.setWidth_eq,show 65535 = 2^16-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
      change d.val % 2^16 = _
      unfold Wraps modulus at h
      omega
    · rw [ite_eq_right (show ¬ _ < high by change ¬ (UScalar.hcast .I64 d : Std.I64).val < high.val; rw [i]; exact b)]
      refine ⟨_,rfl,?_⟩
      rw [admit,ite_eq_right (by simp [b])]; rfl
  · rw [ite_eq_right (show ¬ low ≤ _ by change ¬ low.val ≤ (UScalar.hcast .I64 d : Std.I64).val; rw [i]; exact a)]
    refine ⟨_,rfl,?_⟩
    rw [admit,ite_eq_right (by simp [a])]; rfl

theorem checked (s : Std.U64) (a : Std.I64) (x : Int) (is : x = (s.val : Int)+a.val) :
    (0 ≤ x ∧ x < 2^64 ∧ ∃ v, U64.checked_add_signed s a = some v ∧ (v.val : Int) = x) ∨
      (¬ (0 ≤ x ∧ x < 2^64) ∧ U64.checked_add_signed s a = none) := by
  have h := UScalar.checked_add_signed_spec s a
  have top : UScalar.max .U64 = 18446744073709551615 := by simp [Std.U64.max,Std.U64.numBits]
  unfold U64.checked_add_signed
  revert h
  cases UScalar.checked_add_signed s a with
  | some z => intro h; exact .inl ⟨by simp only at h; omega,by simp only [top] at h; omega,z,rfl,by simp only at h; omega⟩
  | none => intro h; exact .inr ⟨by simp only [top] at h; omega,rfl⟩

/-- For each field that the reference has, Bald writes the bits that the reference writes, and refuses
exactly the values that the reference refuses or that need a sum outside 64 bits. -/
theorem agrees (k : EhReloc) (f : Form) (rel : Bool) (known : form k = some (f,rel)) (symbol : Std.U64)
    (addend : Std.I64) (place : Std.U64) :
    ∃ r, k.value symbol addend place false = ok r ∧ r.map (·.val) =
      if f.admit (expression rel symbol addend place) ∧ Whole k symbol addend then
        some (f.bits (expression rel symbol addend place)) else none := by
  have sum := wraps_sum symbol addend _ rfl
  have less := wraps_less (p := place) sum
  cases k <;> simp only [form,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at known <;> obtain ⟨rfl,rfl⟩ := known <;>
    simp only [expression,EhReloc.value,lift,bind_ok,Whole,ite_true,Bool.false_eq_true,ite_false,Int.sub_zero,and_true]
  · rcases checked symbol addend _ rfl with ⟨a,b,v,run,is⟩ | ⟨out,run⟩
    · refine ⟨_,rfl,?_⟩
      rw [run,ite_eq_left ⟨rfl,a,b⟩]
      simp only [Option.map_some,Option.some.injEq]
      change _ = (((symbol.val : Int)+addend.val) % (18446744073709551616 : Int)).toNat
      omega
    · refine ⟨_,rfl,?_⟩
      rw [run,ite_eq_right (fun h => out h.2)]; rfl
  · refine ⟨_,rfl,?_⟩
    rw [ite_eq_left (show Form.wide.admit _ = true from rfl)]
    simp only [Option.map_some,Option.some.injEq]
    change _ = (((symbol.val : Int)+addend.val-place.val) % (18446744073709551616 : Int)).toNat
    unfold Wraps modulus at less
    omega
  · obtain ⟨o,run,is⟩ := signed_word less
    simp only [run,bind_ok]
    exact widened is
  · rcases checked symbol addend _ rfl with ⟨a,b,v,run,is⟩ | ⟨out,run⟩
    · obtain ⟨o,run',is'⟩ := unsigned_word (d := v) (x := (symbol.val : Int)+addend.val) (by unfold Wraps modulus; omega)
      simp only [run,run',bind_ok]
      have all : (Form.unsigned.admit ((symbol.val : Int)+addend.val) = true ∧ 0 ≤ (symbol.val : Int)+addend.val ∧
        (symbol.val : Int)+addend.val < 2^64) ↔ Form.unsigned.admit ((symbol.val : Int)+addend.val) = true := ⟨(·.1),(⟨·,a,b⟩)⟩
      simp only [all]
      exact widened is'
    · simp only [run]
      refine ⟨_,rfl,?_⟩
      rw [ite_eq_right (fun h => out h.2)]; rfl
  · obtain ⟨o,run,is⟩ := signed_word sum
    simp only [run,bind_ok]
    exact widened is
  · exact half_word sum _ _ _ rfl rfl
  · exact half_word less _ _ _ rfl rfl

theorem short_word (d : Std.U64) (h : d.val < 4294967296) :
    ∃ v, bald_binary_write.unsigned32 d = ok (some v) ∧ v.val = d.val := by
  have top : Std.U32.max = 4294967295 := by simp [Std.U32.max,Std.U32.numBits]
  obtain ⟨r,run,small,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec d)
  obtain ⟨v,rfl,is⟩ := small (by omega)
  exact ⟨v,by simp only [bald_binary_write.unsigned32,run,bind_ok,core.result.Result.ok],is⟩

/-- The second word of an FDE is its distance from the CIE, as the reference counts it from the start
of the section. -/
theorem points_back (fde cie base : Std.U64) (off origin : Nat) (atFde : fde.val = base.val+off) (atCie : cie.val = base.val+origin)
    (order : origin ≤ off+4) (room : base.val+off+4 < 18446744073709551616) (near : off+4-origin < 4294967296) :
    ∃ r, cie_pointer fde cie = ok (some r) ∧ r.val = off+4-origin := by
  have top : Std.U64.max = 18446744073709551615 := by simp [Std.U64.max,Std.U64.numBits]
  have plus : ∃ z, U64.checked_add fde 4#u64 = some z ∧ z.val = fde.val+4 := by
    have h := Std.U64.checked_add_bv_spec fde 4#u64
    revert h
    cases U64.checked_add fde 4#u64 with
    | none => intro h; simp at h; omega
    | some z => intro h; exact ⟨z,rfl,by simpa using h.2.1⟩
  obtain ⟨z,plus,isz⟩ := plus
  have less : ∃ d, U64.checked_sub z cie = some d ∧ d.val = z.val-cie.val := by
    have h := Std.U64.checked_sub_bv_spec z cie
    revert h
    cases U64.checked_sub z cie with
    | none => intro h; simp only at h; omega
    | some d => intro h; exact ⟨d,rfl,h.2.1⟩
  obtain ⟨d,less,isd⟩ := less
  obtain ⟨v,run,is⟩ := short_word d (by omega)
  refine ⟨v,?_,by omega⟩
  unfold cie_pointer
  simp only [lift,bind_ok,plus,core.option.Try.branch,less,run]

#print axioms agrees
#print axioms points_back
end FrameField
