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

-- Skip writes missing the block. For a write which starts earlier, drop
-- its prefix once so that all 64 lookups start near the head of the list.
private def window (start : Nat) : List (Nat × ByteArray) → List (Nat × List UInt8)
  | [] => []
  | (p,b)::ws =>
    if p < start+64 ∧ start-p < b.size then
      (if p ≤ start then (start, b.data.toList.drop (start-p)) else (p,b.data.toList)) :: window start ws
    else window start ws

private def readAt (w : Nat × List UInt8) (i : Nat) : Option UInt8 :=
  if w.1 ≤ i then w.2[i-w.1]? else none

private def fetch : List (Nat × List UInt8) → Nat → UInt8
  | [], _ => 0
  | w::ws, i => (readAt w i).getD (fetch ws i)

private theorem window_look (start k : Nat) (hk : k < 64) (ws : List (Nat × ByteArray)) :
    look ws (start+k) = fetch (window start ws) (start+k) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨p,b⟩ := w
    have hit (h : p ≤ start+k ∧ start+k-p < b.size) :
        p < start+64 ∧ start-p < b.size :=
      ⟨Nat.lt_of_le_of_lt h.1 (Nat.add_lt_add_left hk start),
        Nat.lt_of_le_of_lt (Nat.sub_le_sub_right (Nat.le_add_right start k) p) h.2⟩
    rw [window]
    split
    · rw [look, fetch]
      have e : readAt (if p ≤ start then (start, b.data.toList.drop (start-p))
          else (p,b.data.toList)) (start+k) = readAt (p,b.data.toList) (start+k) := by
        split
        · rename_i h
          simp only [readAt, ite_eq_left (Nat.le_add_right start k),
            ite_eq_left (Nat.le_trans h (Nat.le_add_right start k)), Nat.add_sub_cancel_left,
            List.getElem?_drop, Nat.sub_add_comm h]
        · rfl
      rw [e, readAt, ih]
      by_cases h : p ≤ start+k
      · rw [ite_eq_left h]
        by_cases hb : start+k-p < b.size
        · rw [dite_eq_left (And.intro h hb),
            List.getElem?_eq_getElem (show start+k-p < b.data.toList.length from hb)]
          rfl
        · rw [dite_eq_right (fun hh => hb hh.2),
            List.getElem?_eq_none (show b.data.toList.length ≤ start+k-p from Nat.le_of_not_lt hb)]
          rfl
      · rw [dite_eq_right (fun hh => h hh.1), ite_eq_right h]; rfl
    · rename_i miss
      rw [look, dite_eq_right (fun h => miss (hit h)), ih]

private theorem split_bound {a b : Bool} : (a && b) = true → a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private theorem window_part (ws : List (Nat × ByteArray)) (start : Nat) (ps : List Nat)
    (bound : (ps.all fun p => decide (p < 64)) = true) :
    ps.foldr (fun p n => (look ws (start+p)).toNat + 256*n) 0 =
    ps.foldr (fun p n => (fetch (window start ws) (start+p)).toNat + 256*n) 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ⟨here, rest⟩ := split_bound bound
    rw [List.foldr_cons, List.foldr_cons, window_look start p (of_decide_eq_true here), ih rest]

private theorem window_same (ws : List (Nat × ByteArray)) (start v : Nat) (ps : List Nat)
    (bound : (ps.all fun p => decide (p < 64)) = true) :
    (ps.all fun p => (look ws (start+p)).toNat == v >>> (8*(start+p)) % 256) =
    (ps.all fun p => (fetch (window start ws) (start+p)).toNat == v >>> (8*(start+p)) % 256) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ⟨here, rest⟩ := split_bound bound
    rw [List.all_cons, List.all_cons, window_look start p (of_decide_eq_true here), ih rest]

private theorem offsets : ((List.range 64).all fun p => decide (p < 64)) = true := by decide +kernel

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
    let shape := mkIdent `shape
    elabCommand (← `(abbrev $x : Nat := $(quote v)
      theorem $proof : $part $i = $x := by
        check_block (window_part $shape.1.2 (64*$i) _ offsets)))

open Lean Elab Command in
local elab_rules : command
  | `(theorem $x:ident : Same $i:num := by decide +kernel) => do
    let same := mkIdent `Same
    let shape := mkIdent `shape
    let whole := mkIdent `whole
    elabCommand (← `(theorem $x : $same $i := by
      check_block (window_same $shape.1.2 (64*$i) $whole _ offsets)))

numbered_file own 13096
end SystemExample
