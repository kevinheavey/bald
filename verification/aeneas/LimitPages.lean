import LimitReport
import OverflowMode

/-! Separate the command line byte limit, the PIC growth cap in pages,
and the largest encodable page count. On wasm32 the byte-page growth
cap is one below the 4 GiB command line limit. -/
open Aeneas Aeneas.Std Result limits
namespace Wasm.Limits

def bounds (kind : PageSize) (wide : Bool) : PageBounds :=
  match kind, wide with
  | .Byte, false     => ⟨kind,1#u64,4294967296#u64,4294967295#u64,4294967295#u64⟩
  | .Standard, false => ⟨kind,65536#u64,4294967296#u64,65536#u64,65536#u64⟩
  | .Byte, true      => ⟨kind,1#u64,17179869184#u64,17179869184#u64,18446744073709551615#u64⟩
  | .Standard, true  => ⟨kind,65536#u64,17179869184#u64,262144#u64,281474976710656#u64⟩

theorem new (p : PageSize) (wide : Bool) :
    PageBounds.new p wide = ok (bounds p wide) := by
  have a : 1#u64 <<< 32#i32 = ok 4294967296#u64 := rfl
  have b : 1#u64 <<< 34#i32 = ok 17179869184#u64 := rfl
  have c : 1#u64 <<< 48#i32 = ok 281474976710656#u64 := rfl
  have d : 4294967296#u64 / 1#u64 = ok 4294967296#u64 := rfl
  have e : 4294967296#u64 / 65536#u64 = ok 65536#u64 := rfl
  have f : 17179869184#u64 / 1#u64 = ok 17179869184#u64 := rfl
  have g : 17179869184#u64 / 65536#u64 = ok 262144#u64 := rfl
  cases p <;> cases wide <;>
    simp [PageBounds.new,PageSize.bytes,bounds,OverflowMode.left64 a,
      OverflowMode.left64 b,OverflowMode.left64 c,d,e,f,g,lift] <;> rfl

theorem positive (p : PageSize) (wide : Bool) : 0 < (bounds p wide).page.val := by
  cases p <;> cases wide <;> decide

def word (n : Nat) : Std.U64 := ⟨BitVec.ofNat _ n⟩

theorem val (n : Nat) : (word n).val = n % 2^64 := rfl
theorem lt (x : Std.U64) : x.val < 2^64 := x.bv.isLt

theorem small (n : Nat) (h : n < 2^64) : (word n).val = n := by
  rw [val,Nat.mod_eq_of_lt h]

def up (x p : Std.U64) := word (x.val ⌈/⌉ p.val)
def down (x p : Std.U64) := word (x.val / p.val)

theorem rounded (x p : Std.U64) (hp : 0 < p.val) :
    (up x p).val = x.val ⌈/⌉ p.val := by
  apply small
  exact lt_of_le_of_lt ((ceilDiv_le_iff_le_mul hp).2
    (Nat.le_mul_of_pos_left x.val hp)) (lt x)

theorem divided (x p : Std.U64) : (down x p).val = x.val / p.val :=
  small _ (lt_of_le_of_lt (Nat.div_le_self _ _) (lt x))

theorem round (x p : Std.U64) (hp : 0 < p.val) :
    core.num.U64.div_ceil x p = ok (up x p) := by
  rw [core.num.U64.div_ceil,UScalar.div_ceil,dite_eq_right (Nat.ne_of_gt hp)]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq,rounded _ _ hp]

theorem divide (x p : Std.U64) (hp : 0 < p.val) :
    x / p = ok (down x p) := by
  obtain ⟨q,h,v⟩ := UScalar.div_spec x (y := p) (Nat.ne_of_gt hp)
  rw [h]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [divided,v]

#print axioms new
#print axioms round
#print axioms divide
end Wasm.Limits
