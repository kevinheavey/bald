import CliCountRefines

/-! The worker limit, the integer width and the implicit ThinLTO
operand are separate checks. In particular ELF LLD interprets the
worker count in base zero but passes the spelling through to ThinLTO,
which accepts decimal u32 values. -/
open Aeneas Aeneas.Std Result bald_args_threads CliCount
namespace CliThreads

def grammar (lld llvm : Bool) : Grammar :=
  if lld then .ElfLld else if llvm then .Decimal else .BaseZero

theorem choose (lld llvm : Bool) :
    Grammar.select lld llvm = ok (grammar lld llvm) := by
  cases lld <;> cases llvm <;> rfl

def count (g : Grammar) (bs : List Nat) : Option Nat :=
  match g with
  | .Decimal => number 10 bs
  | .BaseZero | .ElfLld => let p := CliDriver.radix bs; number p.1 p.2

def limit (cap : Std.Usize) (n : Nat) : Option Std.Usize :=
  if h : 1 ≤ n ∧ n ≤ cap.val then
    some (UScalar.ofNatCore n (Nat.lt_of_le_of_lt h.2 cap.bv.isLt))
  else none

def fallback (bs : List Nat) : Bool :=
  !(number 10 bs).any (fun n => decide (n < 2^32))

def selected (g : Grammar) (s : Str) (n : Std.Usize) : Selection :=
  match g with
  | .ElfLld => if fallback (code s) then .InvalidFallback n s else .Count n
  | .BaseZero | .Decimal => .Count n

def parse (cap : Std.Usize) (g : Grammar) (s : Str) : Option Threads :=
  ((count g (code s)).bind (limit cap)).map (selected g s)

theorem accepted (cap : Std.Usize) (g : Grammar) (s : Str) (w : Std.Usize) :
    parse cap g s = some (selected g s w) ↔
      count g (code s) = some w.val ∧ 1 ≤ w.val ∧ w.val ≤ cap.val := by
  have inj (a b : Std.Usize) : selected g s a = selected g s b ↔ a = b := by
    cases g <;> simp [selected]
    split <;> simp
  cases h : count g (code s) with
  | none => simp [parse, h]
  | some n =>
    simp only [parse, h, Option.bind_some, limit, Option.some.injEq]
    split
    · rw [Option.map_some, Option.some.injEq, inj, UScalar.eq_equiv, UScalar.ofNatCore_val_eq]
      omega
    · simp; omega

theorem cap_width (cap : Std.Usize) : cap.val < 2^64 := by
  have small : cap.val < 2^System.Platform.numBits := cap.bv.isLt
  rcases System.Platform.numBits_eq with h | h <;> rw [h] at small <;> omega

theorem cast_eq (x : Std.U64) (h : x.val ≤ UScalar.max .Usize) :
    (UScalar.cast .Usize x).val = x.val := by
  have cast := UScalar.cast_inBounds_spec (src_ty := .U64) (tgt_ty := .Usize) x (by scalar_tac)
  simp only [lift, WP.spec_ok] at cast
  exact cast

theorem interval (x cap : Std.Usize) :
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ⟨1#usize, cap, false⟩ x =
        ok (decide (1 ≤ x.val ∧ x.val ≤ cap.val)) := by
  unfold core.ops.range.RangeInclusive.contains
  change Aeneas.Std.bind (ok (decide (1 ≤ x.val))) (fun b =>
    if !b then ok false else ok (decide (x.val ≤ cap.val))) = _
  rw [bind_ok, Bool.decide_and]
  cases decide (1 ≤ x.val) <;> simp

end CliThreads
