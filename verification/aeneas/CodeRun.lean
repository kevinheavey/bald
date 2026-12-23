import Mathlib.Data.List.Basic

/-! Run a few fixed-width instructions, for the meaning of the code that a patch writes. -/
namespace CodeRun

structure Machine where
  pc : BitVec 64
  reg : Nat → BitVec 64

/-- The registers with a new value in one of them. -/
def Machine.set (m : Machine) (r : Nat) (v : BitVec 64) : Nat → BitVec 64 := fun q => if q = r then v else m.reg q

/-- `n` instructions of the code that starts at `base`. Leaving the code, or a word that `step` does not know, gives nothing. -/
def run (step : BitVec 32 → Machine → Option Machine) (base : BitVec 64) (code : List (BitVec 32)) :
    Nat → Machine → Option Machine
  | 0, m => some m
  | n + 1, m =>
    if (m.pc - base).toNat % 4 = 0 then
      (code[(m.pc - base).toNat / 4]?).bind fun w => (step w m).bind (run step base code n)
    else none

/-- One instruction of the run, at the word `i`. -/
theorem fetch {step : BitVec 32 → Machine → Option Machine} {base : BitVec 64} {code : List (BitVec 32)} {m m' : Machine}
    {w : BitVec 32} (i n : Nat) (small : i < 2^32) (here : m.pc = base + BitVec.ofNat 64 (4 * i)) (word : code[i]? = some w)
    (does : step w m = some m') : run step base code (n + 1) m = run step base code n m' := by
  have at_ : (m.pc - base).toNat = 4 * i := by
    rw [here,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat]; omega
  rw [run,at_,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by decide),word]
  simp [does]

end CodeRun
