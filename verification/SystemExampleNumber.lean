import SystemExampleWrites
import SparseNumber

/-! The file as one number. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SparseFile
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

-- Assemble a candidate in write order, visiting each payload once. The kernel
-- still checks each block against the original byte-by-byte lookup.
private def pack (ws : List (Nat × ByteArray)) : Nat :=
  ws.foldr (fun (p, b) acc =>
    let lo := 8*p
    let hi := lo + 8*b.size
    let data := b.data.toList.foldr (fun c n => c.toNat + 256*n) 0
    acc % (1 <<< lo) + (data <<< lo) + ((acc >>> hi) <<< hi)) 0

private def pieces : {x : Nat × List (Nat × ByteArray) // own = paint x.1 x.2} := ⟨(_,_),rfl⟩
computed packedWrites : Nat := pack pieces.1.2

-- As in VerifiedSparseNumber, certify the packed rows once. Keep this file's
-- original pack and both independent check_block proofs.
-- Repeated indexing into a long payload (especially the final directory)
-- dominates kernel reduction. Encode each write once, retaining its length
-- even when its high bytes are zero.
private def encode (xs : List UInt8) : Nat :=
  xs.foldr (fun c n => c.toNat + 256*n) 0

private theorem digit (xs : List UInt8) (i : Nat) (h : i < xs.length) :
    xs[i].toNat = encode xs >>> (8*i) % 256 := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i h)
  | cons x xs ih =>
    change _ = (x.toNat + 256 * encode xs) >>> (8*i) % 256
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.shiftRight_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.toNat_lt]
      rfl
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm (8*i),Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ 8]
      change _ = ((x.toNat + 256 * encode xs) / 256) >>> (8*i) % 256
      rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt x.toNat_lt,Nat.zero_add]
      exact ih i (Nat.lt_of_succ_lt_succ h)

private def compress (ws : List (Nat × ByteArray)) :=
  ws.map fun (a,b) => (a,b.size,encode b.data.toList)

private def packedLookup : List (Nat × Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a,len,n) :: ws, i =>
    if a ≤ i ∧ i-a < len then n >>> (8*(i-a)) % 256 else packedLookup ws i

private theorem read_eq (ws : List (Nat × ByteArray)) (i : Nat) :
    (look ws i).toNat = packedLookup (compress ws) i := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨a,b⟩ := w
    change _ = packedLookup ((a,b.size,encode b.data.toList) :: compress ws) i
    unfold look packedLookup
    split
    · rename_i h
      exact digit b.data.toList (i-a) h.2
    · exact ih

-- Keep first-write precedence. A discarded write cannot supply any of
-- the 64 bytes, even if the block starts in the middle of a write.
private def overlap (lo : Nat) (ws : List (Nat × Nat × Nat)) :=
  ws.filter fun w => decide (w.1 < lo+64 ∧ lo-w.1 < w.2.1)

private theorem overlap_eq (lo p : Nat) (hp : p < 64) (ws : List (Nat × Nat × Nat)) :
    packedLookup ws (lo+p) = packedLookup (overlap lo ws) (lo+p) := by
  unfold overlap
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨a,len,n⟩ := w
    rw [List.filter_cons]
    split
    · unfold packedLookup; rw [ih]
    · rename_i miss
      rw [packedLookup.eq_2,ite_eq_right]
      · exact ih
      · exact fun h => miss (decide_eq_true ⟨Nat.lt_of_le_of_lt h.1 (Nat.add_lt_add_left hp lo),
          Nat.lt_of_le_of_lt (Nat.sub_le_sub_right (Nat.le_add_right lo p) a) h.2⟩)

-- Prove the range bound directly to keep the block proofs at propext.
private theorem bound : ∀ p ∈ List.range 64, p < 64 := by decide +kernel

section
variable {ws : List (Nat × ByteArray)} {rows : List (Nat × Nat × Nat)}
  (packed : compress ws = rows)
include packed

private theorem byte_eq (lo p : Nat) (hp : p < 64) :
    (look ws (lo+p)).toNat = packedLookup (overlap lo rows) (lo+p) := by
  rw [read_eq,packed,overlap_eq lo p hp]

private theorem digits_eq (lo : Nat) (ps : List Nat) (h : ∀ p ∈ ps, p < 64) :
    ps.foldr (fun p n => (look ws (lo+p)).toNat + 256*n) 0 =
    ps.foldr (fun p n => packedLookup (overlap lo rows) (lo+p) + 256*n) 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldr_cons,List.foldr_cons,byte_eq packed lo p (h p (.head _)),
        ih (fun i hi => h i (.tail _ hi))]

private def checks (ws : List (Nat × Nat × Nat)) (lo n : Nat) (ps : List Nat) :=
  ps.all fun p => packedLookup (overlap lo ws) (lo+p) == n >>> (8*(lo+p)) % 256

private theorem checks_eq (lo n : Nat) (ps : List Nat) (h : ∀ p ∈ ps, p < 64) :
    (ps.all fun p => (look ws (lo+p)).toNat == n >>> (8*(lo+p)) % 256) =
    checks rows lo n ps := by
  unfold checks
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.all_cons,List.all_cons,byte_eq packed lo p (h p (.head _)),
        ih (fun i hi => h i (.tail _ hi))]

end

computed indexedWrites : List (Nat × Nat × Nat) := compress pieces.1.2

private theorem split_bound {a b : Bool} : (a && b) = true → a = true ∧ b = true := by
  cases a <;> cases b <;> decide

-- Certify a run of empty blocks once, then use it in both checks. Endpoints
-- are exclusive on the right. A write may not intersect any byte in the run.
private def clear (ws : List (Nat × Nat × Nat)) (a b : Nat) :=
  ws.all fun w => decide (64*b ≤ w.1 ∨ w.1 + w.2.1 ≤ 64*a)

private theorem empty_window {ws : List (Nat × Nat × Nat)} {a b q : Nat}
    (h : clear ws a b = true) (hq : a ≤ q ∧ q < b) : overlap (64*q) ws = [] := by
  unfold overlap
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨p, bytes⟩ := w
    have ⟨here, rest⟩ := split_bound h
    have e : 64*b ≤ p ∨ p + bytes.1 ≤ 64*a := of_decide_eq_true here
    have miss : ¬(p < 64*q+64 ∧ 64*q-p < bytes.1) := by
      intro hit
      cases e with
      | inl after =>
        have le : 64*q+64 ≤ 64*b := Nat.mul_le_mul_left 64 hq.2
        exact Nat.not_le_of_lt hit.1 (Nat.le_trans le after)
      | inr before =>
        have le := Nat.le_trans before (Nat.mul_le_mul_left 64 hq.1)
        exact Nat.not_le_of_lt hit.2 (Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ le))
    rw [List.filter_cons, ite_eq_right (fun h => miss (of_decide_eq_true h)), ih rest]

private theorem hole_part {a b : Nat}
    (h : clear indexedWrites a b = true) (q : Nat) (hq : a ≤ q ∧ q < b) :
    (List.range 64).foldr (fun p n => (look pieces.1.2 (64*q+p)).toNat + 256*n) 0 = 0 := by
  rw [digits_eq indexedWrites_is _ _ bound, empty_window h hq]
  suffices ∀ ps : List Nat, ps.foldr (fun _ n => 0 + 256*n) 0 = 0 from this _
  intro ps
  induction ps with
  | nil => rfl
  | cons _ _ ih => rw [List.foldr_cons, ih]

private theorem hole_same {a b : Nat}
    (h : clear indexedWrites a b = true) (q : Nat) (hq : a ≤ q ∧ q < b) (v : Nat) :
    ((List.range 64).all fun p => (look pieces.1.2 (64*q+p)).toNat == v >>> (8*(64*q+p)) % 256) =
    ((List.range 64).all fun p => 0 == v >>> (8*(64*q+p)) % 256) := by
  rw [checks_eq indexedWrites_is _ v _ bound, checks, empty_window h hq]
  rfl

private theorem gap₁ : clear indexedWrites 9 64 = true := by decide +kernel
private theorem gap₂ : clear indexedWrites 65 128 = true := by decide +kernel
private theorem gap₃ : clear indexedWrites 131 192 = true := by decide +kernel

private def gapProof (q : Nat) : Option Lean.Name :=
  if 9 ≤ q ∧ q < 64 then some ``gap₁
  else if 65 ≤ q ∧ q < 128 then some ``gap₂
  else if 131 ≤ q ∧ q < 192 then some ``gap₃
  else none

-- Check a window equality at the original statement. Definitional equality
-- forces the kernel to reduce its right side to the claimed numeral or true.
local syntax "check_block " term : tactic

open Lean Elab Tactic Meta in
local elab_rules : tactic
  | `(tactic| check_block $e:term) => withMainContext do
    let g ← getMainGoal
    let proof ← elabTerm e none
    let name ← mkAuxLemma [] (← g.getType) proof
    g.assign (mkConst name)

-- Specialize the two independent kernel checks emitted by numbered_file.
open Lean Elab Command in
local elab_rules : command
  | `(computed $x:ident : Nat := part $i:num) => do
    let .lit (.natVal n) := (← getConstInfo ``packedWrites).value! | throwError "expected packed numeral"
    let v := (n >>> (512*i.getNat)) % 2^512
    let proof := mkIdent (x.getId.appendAfter "_is")
    let part := mkIdent `part
    let term ← match gapProof i.getNat with
      | some gap => `((hole_part $(mkIdent gap) $i (by decide)))
      | none => `((digits_eq indexedWrites_is (64*$i) _ bound))
    elabCommand (← `(abbrev $x : Nat := $(quote v)
      theorem $proof : $part $i = $x := by
        check_block $term))

open Lean Elab Command in
local elab_rules : command
  | `(theorem $x:ident : Same $i:num := by decide +kernel) => do
    let same := mkIdent `Same
    let whole := mkIdent `whole
    let term ← match gapProof i.getNat with
      | some gap => `((hole_same $(mkIdent gap) $i (by decide) $whole))
      | none => `((checks_eq indexedWrites_is (64*$i) $whole _ bound))
    elabCommand (← `(theorem $x : $same $i := by
      check_block $term))

numbered_file own 13096
end SystemExample
