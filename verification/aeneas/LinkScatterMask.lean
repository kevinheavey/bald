import LinkKeyRoute

/-! A file has one bit per shard. A zero key sets the bit for the
row's shard. A nonzero key must leave even a previously set bit alone.
The next phase may bypass the bucket exactly when that bit is clear. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Scatter
set_option maxHeartbeats 2900000

def raw (q : Keys.Label) : Std.U32 :=
  match q.symbol with
  | .extra _ => 0#u32
  | .key k => k

def note (m : Std.U16) (q : Keys.Label) : Result Std.U16 := do
  let flag := if (raw q).val = 0 then 1#u16 else 0#u16
  let bit ← flag <<< Keys.hostIndex q.shard
  ok (m ||| bit)

def probe (m : Std.U16) (i : Nat) : Result Bool := do
  let bit ← 1#u16 <<< Keys.hostIndex i
  ok ((m &&& bit) != 0#u16)

private def one (i : Nat) : Std.U16 := ⟨1#16 <<< i⟩

private theorem shift (i : Nat) (lt : i < 16) (x : Std.U16) :
    x <<< Keys.hostIndex i = ok (⟨x.bv <<< i⟩ : Std.U16) := by
  change UScalar.shiftLeft _ (Keys.hostIndex i).val = _
  rw [Keys.host_index (by scalar_tac),UScalar.shiftLeft,
    ite_eq_left (show i < UScalarTy.U16.numBits from lt)]
  rfl

private theorem power (i : Nat) (lt : i < 16) : (one i).val = 2^i := by
  change (1#16 <<< i).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt]
  · simp
  · simp only [BitVec.toNat_ofNat,Nat.one_mod,Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) lt

theorem tested (m : Std.U16) (i : Nat) (lt : i < 16) :
    probe m i = ok (m.val.testBit i) := by
  have same : ((m &&& one i) != 0#u16) = m.val.testBit i := by
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne]
    have bit (j : Nat) : (m &&& one i).val.testBit j = (m.val.testBit j && decide (i = j)) := by
      rw [UScalar.val_and,power i lt,Nat.testBit_and,Nat.testBit_two_pow]
    constructor
    · intro nz
      by_contra bad
      apply nz
      apply UScalar.eq_of_val_eq
      apply Nat.eq_of_testBit_eq
      intro j
      rw [bit]
      by_cases eq : i = j
      · subst j
        simp at bad
        simp [bad]
      · simp [eq]
    · intro active eq
      have h := bit i
      simp [eq,active] at h
  rw [probe,shift i lt,bind_ok]
  exact congrArg ok same

theorem noted {q : Keys.Label} {n : Std.Usize} (valid : Keys.Legal n q)
    (lt : q.shard < 16) (m : Std.U16) :
    ∃ v, note m q = ok v ∧ ∀ i, v.val.testBit i = true ↔
      m.val.testBit i = true ∨ ∃ stamp, q = ⟨i,.extra stamp⟩ := by
  obtain ⟨j,k | s⟩ := q
  · have pos := valid.1
    refine ⟨m,?_,?_⟩
    · rw [note,raw,ite_eq_right (Nat.ne_of_gt pos),shift _ lt,bind_ok]
      congr 1
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_or]
      change _ ||| (0#16 <<< j).toNat = _
      simp
    · simp
  · refine ⟨m ||| one j,?_,?_⟩
    · rw [note,raw,ite_eq_left (show (0#u32).val = 0 from rfl),shift _ lt,bind_ok]
      rfl
    · intro i
      rw [UScalar.val_or,power _ lt,Nat.testBit_or,Nat.testBit_two_pow]
      simp

end LinkReference.Scatter
