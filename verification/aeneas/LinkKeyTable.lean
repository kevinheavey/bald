import LinkKeyNumbering

/-! The shard count precedes later ranges and the shard base
precedes the whole shard. The second pass adds only the latter. -/
open Aeneas Aeneas.Std Result ControlFlow KeyBitmap LinkReference.Slots
namespace LinkReference.Keys
set_option maxHeartbeats 3500000

structure Built (gs : Groups) (seed : Nat) (t : Table) : Prop where
  bases : t.bases.val.length = gs.val.length
  words : t.words.val.length = gs.val.length
  first : ∀ i, i < gs.val.length → t.bases.val[i]? = some (baseAt seed gs i)
  bits : ∀ i, i < gs.val.length → t.words.val[i]? = some (bitsAt gs i)
  fit : seed + pop (cells gs.val) < 2^32

def build (gs : Groups) (bases : Bases) (words : Bits) (initial base : Std.U32) :
    Result (Std.U32 × Table) := do
  let result ← number_keys gs bases words initial
  let global ← rebase_keys result.2.1 base
  ok (result.1,⟨global,result.2.2⟩)

variable {gs : Groups} {seed : Nat} {base : Std.U32}

private theorem shifted (fit : base.val + seed + pop (cells gs.val) < 2^32) (i : Nat) :
    baseAt seed gs i + base = ok (baseAt (base.val + seed) gs i) := by
  apply add
  rw [base_val (show seed + pop (cells gs.val) < 2^32 by omega),base_val fit]
  unfold start
  omega

private theorem loop_shift (fit : base.val + seed + pop (cells gs.val) < 2^32)
    (i : Std.Usize) (n : Nat) (count : i.val + n = gs.val.length)
    (bases : Bases) (len : bases.val.length = gs.val.length)
    (unread : ∀ j, i.val ≤ j → j < gs.val.length → bases.val[j]? = some (baseAt seed gs j)) :
    ∃ b, rebase_keys_loop bases base i = ok b ∧
      Written bases b i.val (baseAt (base.val + seed) gs) := by
  induction n generalizing i bases with
  | zero =>
    have last : i.val = bases.val.length := by omega
    refine ⟨bases,?_,by rw [last]; exact Written.done ..⟩
    unfold rebase_keys_loop
    rw [loop.eq_1]
    simp [rebase_keys_loop.body,last]
  | succ n ih =>
    have inside : i.val < bases.val.length := by omega
    obtain ⟨j,inc,hj⟩ := following i (inside.trans_le bases.property)
    have step : rebase_keys_loop.body base bases i =
        ok (cont (bases.set i (baseAt (base.val + seed) gs i.val),j)) := by
      have idx : i < Slice.len bases := by simpa using inside
      have read : Slice.index_usize bases i = ok (baseAt seed gs i.val) := by
        simp [Slice.index_usize,unread i.val le_rfl (by omega)]
      rw [rebase_keys_loop.body,ite_eq_left idx,read,bind_ok]
      simp only [bothLiftAdd (shifted fit i.val),changed bases i _ inside,bothInc inc,bind_ok]
    obtain ⟨b,tail,bc⟩ := ih j (by omega) (bases.set i (baseAt (base.val + seed) gs i.val))
      (by simpa using len) (by
        intro k ge lt
        simp [show i.val ≠ k by omega,unread k (by omega) lt])
    rw [hj] at bc
    refine ⟨b,?_,Written.store inside bc⟩
    unfold rebase_keys_loop
    rw [loop.eq_1]
    simp only [step,bind_ok]
    exact tail

theorem built (valid : ∀ g ∈ gs.val, BinaryWord g)
    (initial base : Std.U32) (fit : base.val + initial.val + pop (cells gs.val) < 2^32)
    (bases : Bases) (words : Bits) (bl : bases.val.length = gs.val.length)
    (wl : words.val.length = gs.val.length) :
    ∃ count t, build gs bases words initial base = ok (count,t) ∧
      count.val = initial.val + pop (cells gs.val) ∧ Built gs (base.val + initial.val) t := by
  obtain ⟨count,b,w,call,endVal,bs,ws⟩ := numbered valid initial (by omega) bases words bl wl
  obtain ⟨b',rebase,out⟩ := loop_shift fit 0#usize gs.val.length (by simp) b (bs.length.trans bl)
    (fun j _ lt => bs.set j (Nat.zero_le _) (by omega))
  refine ⟨count,⟨b',w⟩,?_,endVal,out.length.trans (bs.length.trans bl),ws.length.trans wl,?_,?_,fit⟩
  · simp only [build,call,bind_ok,rebase_keys,rebase]
  · intro i inside
    exact out.set i (Nat.zero_le _) (by rw [bs.length,bl]; exact inside)
  · intro i inside
    exact ws.set i (Nat.zero_le _) (by omega)

end LinkReference.Keys
