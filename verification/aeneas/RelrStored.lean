import RelrHashWalk

/-! Reconstruct stored hashes. The low bit of a chain word marks the
end of a run. Recover the original bit by testing the two candidates
against the bucket, in Rust iteration order. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Changes.Gnu
open decode Reader InPlace Edit Names

def recover (v n j : Std.U32) : Option Std.U32 :=
  if n.val = 0 then none else
    let even := v &&& (~~~ 1#u32)
    let odd := v ||| 1#u32
    if even.val % n.val = j.val then some even
    else if odd.val % n.val = j.val then some odd else none

def recoverRust (v n j : Std.U32) : Result (Option Std.U32) := do
  if n.val = 0 then ok none else
    let (a,b) ← hash_pair v
    let hit ← in_bucket a n j
    if hit then ok (some a) else
      let second ← in_bucket b n j
      ok (if second then some b else none)

theorem recoverEq (v n j : Std.U32) : recoverRust v n j = ok (recover v n j) := by
  unfold recoverRust recover
  split
  · rfl
  rename_i nz
  have test (x : Std.U32) : in_bucket x n j = ok (decide (x.val % n.val = j.val)) := by
    obtain ⟨r,run,val⟩ := returned (UScalar.rem_spec x nz)
    simp [in_bucket,run,← val]
    exact ⟨fun e => e ▸ rfl, UScalar.eq_of_val_eq⟩
  simp [hash_pair,lift,test]
  split <;> rfl

-- Changing only the low bit preserves the quotient by two. Consecutive
-- candidates cannot have the same remainder for two or more buckets.
theorem recoverOriginal (v hash n j : Std.U32) (many : 1 < n.val)
    (high : v.val / 2 = hash.val / 2) (bucket : hash.val % n.val = j.val) :
    recoverRust v n j = ok (some hash) := by
  have small : v.val ≤ 4294967295 := by scalar_tac
  have even : (v &&& (~~~ 1#u32)).val = v.val / 2 * 2 := by
    change v.val &&& 4294967294 = _
    have hi : (v.val &&& 4294967294) >>> 1 = v.val >>> 1 := by
      rw [Nat.shiftRight_and_distrib]
      change v.val >>> 1 &&& (2^31 - 1) = _
      exact Nat.and_two_pow_sub_one_of_lt_two_pow (by rw [Nat.shiftRight_eq_div_pow]; omega)
    have lo : (v.val &&& 4294967294) % 2^1 = 0 := by rw [Nat.and_mod_two_pow]; simp
    simp only [Nat.shiftRight_eq_div_pow] at hi
    omega
  have odd : (v ||| 1#u32).val = v.val / 2 * 2 + 1 := by
    change v.val ||| 1 = _
    have hi : (v.val ||| 1) >>> 1 = v.val >>> 1 := by
      rw [Nat.shiftRight_or_distrib]; simp
    have lo : (v.val ||| 1) % 2^1 = 1 := by
      rw [Nat.or_mod_two_pow]
      rcases Nat.mod_two_eq_zero_or_one v.val with z|z <;> simp [z]
    simp only [Nat.shiftRight_eq_div_pow] at hi
    omega
  have diff (a : Nat) : a % n.val ≠ (a+1) % n.val := by
    rw [← Nat.mod_add_mod]
    have := Nat.mod_lt a (by omega : 0 < n.val)
    by_cases h : a % n.val + 1 < n.val
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [show a % n.val + 1 = n.val by omega,Nat.mod_self]; omega
  rw [recoverEq]
  simp only [recover,ite_eq_right (show n.val ≠ 0 by omega)]
  rcases show hash.val = v.val / 2 * 2 ∨ hash.val = v.val / 2 * 2 + 1 by omega with e|e
  · have eq : v &&& (~~~ 1#u32) = hash := UScalar.eq_of_val_eq (by omega)
    simp only [eq,bucket,↓reduceIte]
  · have eq : v ||| 1#u32 = hash := UScalar.eq_of_val_eq (by omega)
    have miss : (v &&& (~~~ 1#u32)).val % n.val ≠ j.val := by rw [even,← bucket,e]; exact diff _
    simp only [eq,bucket,ite_eq_right miss,↓reduceIte]

#print axioms recoverOriginal

set_option linter.unusedSimpArgs false in
theorem advanceEq (v : Std.U32) (i : Std.Usize) (bound : i.val < Std.Usize.max) :
    advance v i = ok (next v i) := by
  have add := plusSize i 1#usize (by simp;omega)
  simp [advance,lift,add.1,next]
  split <;> rfl

structure Stored where
  hashes : List Std.U32
  found : Nat

def record (st : Stored) (pos : Nat) (v : Std.U32) : Stored :=
  ⟨st.hashes.set pos v, st.found + 1⟩

def validIndex (h : Shape) (i : Std.Usize) (st : Stored) :=
  decide (h.first.val ≤ i.val ∧ i.val - h.first.val < st.hashes.length ∧ i.val < Std.Usize.max)

-- At most one visit per symbol in a single contiguous run. The final
-- coverage test counts visits across all buckets, as in stored().
def links (t : Text) (h : Shape) (j : Std.U32) : Nat → Std.Usize → Stored → Option Stored
  | 0, i, st => if i.val = 0 then some st else none
  | fuel+1, i, st => do
    if i.val = 0 then some st else if validIndex h i st then
      let v ← word t (chainAt h i.val)
      let x ← recover v h.buckets j
      links t h j fuel (next v i) (record st (i.val - h.first.val) x)
    else none

def runLinks (t : Text) (h : Shape) (j : Std.U32) : Nat → Std.Usize → Stored → Result (Option Stored)
  | 0, i, st => ok (if i.val = 0 then some st else none)
  | fuel+1, i, st => do
    if i.val = 0 then ok (some st) else if validIndex h i st then
      let chain ← load t (chainAt h i.val)
      match chain with
      | none => ok none
      | some v =>
        let x ← recoverRust v h.buckets j
        match x with
        | none => ok none
        | some value =>
          let k ← advance v i
          runLinks t h j fuel k (record st (i.val - h.first.val) value)
    else ok none

theorem linksEq (t : Text) (h : Shape) (j : Std.U32) (fuel : Nat) (i : Std.Usize) (st : Stored) :
    runLinks t h j fuel i st = ok (links t h j fuel i st) := by
  induction fuel generalizing i st with
  | zero => rfl
  | succ fuel ih =>
    rw [runLinks,links]
    split
    · rfl
    split
    · rename_i valid
      have bound := (of_decide_eq_true valid).2.2
      simp only [loadEq,bind_ok]
      cases word t (chainAt h i.val) with
      | none => rfl
      | some v =>
        simp only [recoverEq,bind_ok]
        cases e : recover v h.buckets j <;> simp [advanceEq v i bound,ih,e]
    · rfl

def buckets (t : Text) (h : Shape) : List Nat → Stored → Option Stored
  | [], st => some st
  | j::js, st => do
    let i ← word t (bucketsAt h + j * 4)
    let out ← links t h (scalar j) st.hashes.length (idx i.val) st
    buckets t h js out

def runBuckets (t : Text) (h : Shape) : List Nat → Stored → Result (Option Stored)
  | [], st => ok (some st)
  | j::js, st => do
    let head ← load t (bucketsAt h + j * 4)
    match head with
    | none => ok none
    | some i =>
      let out ← runLinks t h (scalar j) st.hashes.length (idx i.val) st
      match out with
      | none => ok none
      | some st' => runBuckets t h js st'

theorem bucketsEq (t : Text) (h : Shape) (js : List Nat) (st : Stored) :
    runBuckets t h js st = ok (buckets t h js st) := by
  induction js generalizing st with
  | nil => rfl
  | cons j js ih =>
    rw [runBuckets,buckets,loadEq]
    cases word t (bucketsAt h + j * 4) with
    | none => simp
    | some i =>
      simp [linksEq]
      cases links t h (scalar j) st.hashes.length (idx i.val) st <;> simp [ih]

def initial (h : Shape) (count : Nat) : Stored :=
  ⟨List.replicate (count - h.first.val) 0#u32, 0⟩

def stored (t : Text) (h : Shape) (count : Nat) : Option (Slice Std.U32) := do
  if h.buckets.val > 1 ∧ h.first.val ≤ count then
    let out ← buckets t h (List.range h.buckets.val) (initial h count)
    if fit : out.hashes.length ≤ Std.Usize.max then
      if out.found = out.hashes.length then some (Slice.from out.hashes fit) else none
    else none
  else none

def storedRust (t : Text) (h : Shape) (count : Nat) : Result (Option (Slice Std.U32)) := do
  let reuse ← cacheable h
  if reuse ∧ h.first.val ≤ count then
    let result ← runBuckets t h (List.range h.buckets.val) (initial h count)
    match result with
    | none => ok none
    | some out =>
      if fit : out.hashes.length ≤ Std.Usize.max then
        if out.found ≤ Std.Usize.max then
          let full ← covered (idx out.found) (idx out.hashes.length)
          ok (if full then some (Slice.from out.hashes fit) else none)
        else ok none
      else ok none
  else ok none

theorem storedEq (t : Text) (h : Shape) (count : Nat) :
    storedRust t h count = ok (stored t h count) := by
  simp [storedRust,stored,cacheable,bucketsEq]
  split
  · cases buckets t h (List.range h.buckets.val) (initial h count) with
    | none => rfl
    | some out =>
      simp
      split
      · rename_i fit
        split
        · rename_i room
          have same : idx out.found = idx out.hashes.length ↔ out.found = out.hashes.length := by
            refine ⟨fun e => ?_,congrArg idx⟩
            simpa only [idxVal _ room,idxVal _ fit] using congrArg UScalar.val e
          simp [covered,same]
        · simp [show out.found ≠ out.hashes.length by omega]
      · rfl
  · rfl

#print axioms recoverEq
#print axioms storedEq

end Relr.Extracted.Changes.Gnu
