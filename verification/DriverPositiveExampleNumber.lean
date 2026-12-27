import DriverPositiveExampleImage

/-! Give cbv random access to the bytes of the written file. -/
namespace LinkReference.Equivalence.DriverPositiveExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SystemLink.Meaning
open DriverRouteEvidence.Witness (args stateOf j1 job_ given plugged words src o1)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
open SparseFile

-- Use the same little-endian encoding as pack to avoid indexing deep
-- into the header and directory lists for every byte.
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

-- Keep only writes meeting this block and share each payload's encoding
-- across its byte comparisons. Preserve the order of overlapping writes.
private def readByte : List (Nat × ByteArray) → Nat → Nat
  | [], _ => 0
  | (a,b)::ws, i =>
    if a ≤ i ∧ i-a < b.size then encode b.data.toList >>> (8*(i-a)) % 256
    else readByte ws i

private def window (lo : Nat) (ws : List (Nat × ByteArray)) :=
  ws.filter fun w => decide (w.1 < lo+64 ∧ lo-w.1 < w.2.size)

private theorem read_eq (lo p : Nat) (hp : p < 64) (ws : List (Nat × ByteArray)) :
    (look ws (lo+p)).toNat = readByte (window lo ws) (lo+p) := by
  unfold window
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨a,b⟩ := w
    rw [List.filter_cons]
    split
    · rw [look,readByte]
      split
      · rename_i h
        exact digit b.data.toList _ h.2
      · exact ih
    · rename_i miss
      rw [look,dite_eq_right]
      · exact ih
      · exact fun h => miss (decide_eq_true ⟨Nat.lt_of_le_of_lt h.1 (Nat.add_lt_add_left hp lo),
          Nat.lt_of_le_of_lt (Nat.sub_le_sub_right (Nat.le_add_right lo p) a) h.2⟩)

-- Prove the range bound directly to keep the block proofs at propext.
private theorem bound : ∀ p ∈ List.range 64, p < 64 := by decide +kernel

private theorem checks_eq (ws : List (Nat × ByteArray)) (lo n : Nat) (ps : List Nat)
    (h : ∀ p ∈ ps, p < 64) :
    (ps.all fun p => (look ws (lo+p)).toNat == n >>> (8*(lo+p)) % 256) =
    (ps.all fun p => readByte (window lo ws) (lo+p) == n >>> (8*(lo+p)) % 256) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.all_cons,List.all_cons,read_eq lo p (h p (.head _)),
        ih (fun i hi => h i (.tail _ hi))]

-- Check checks_eq at the original Same type. The kernel must reduce
-- the window comparisons to true to accept the auxiliary lemma.
local syntax "check_window " term : tactic

open Lean Elab Tactic Meta in
local elab_rules : tactic
  | `(tactic| check_window $e:term) => withMainContext do
    let g ← getMainGoal
    let proof ← elabTerm e none
    let name ← mkAuxLemma [] (← g.getType) proof
    g.assign (mkConst name)

open Lean Elab Command in
local elab_rules : command
  | `(theorem $x:ident : Same $i:num := by decide +kernel) => do
    let same := mkIdent `Same
    let shape := mkIdent `shape
    let whole := mkIdent `whole
    elabCommand (← `(theorem $x : $same $i := by
      check_window (checks_eq $shape.1.2 (64*$i) $whole _ bound)))

-- Transfer the already checked byte comparisons to the block sum. Induct
-- directly on the list to keep this step free of additional axioms.
private theorem fold_digits (f g : Nat → Nat) (ps : List Nat)
    (h : (ps.all fun p => f p == g p) = true) :
    ps.foldr (fun p n => f p + 256*n) 0 = ps.foldr (fun p n => g p + 256*n) 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have split {a b : Bool} : (a && b) = true → a = true ∧ b = true := by
      cases a <;> cases b <;> decide
    have ⟨here, rest⟩ := split h
    have e : f p = g p := Nat.eq_of_beq_eq_true here
    rw [List.foldr_cons, List.foldr_cons, e, ih rest]

private theorem block_eq (ws : List (Nat × ByteArray)) (i whole v : Nat)
    (h : ((List.range 64).all fun p =>
      (look ws (64*i+p)).toNat == whole >>> (8*(64*i+p)) % 256) = true)
    (digits : (List.range 64).foldr (fun p n => (whole >>> (8*(64*i+p)) % 256) + 256*n) 0 = v) :
    (List.range 64).foldr (fun p n => (look ws (64*i+p)).toNat + 256*n) 0 = v :=
  (fold_digits (fun p => (look ws (64*i+p)).toNat)
    (fun p => whole >>> (8*(64*i+p)) % 256) (List.range 64) h).trans digits

-- Assemble a candidate in write order, visiting each payload once. The kernel
-- checks each byte against the original sparse lookup in numbered_file.
private def pack (ws : List (Nat × ByteArray)) : Nat :=
  ws.foldr (fun (p, b) acc =>
    let lo := 8*p
    let hi := lo + 8*b.size
    let data := encode b.data.toList
    acc % (1 <<< lo) + (data <<< lo) + ((acc >>> hi) <<< hi)) 0

open Lean Elab Term in
local elab "packed_candidate " ws:term : term => do
  let e ← elabTerm (← `(pack $ws)) none
  let .ok (.lit (.natVal v)) := Lean.Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e)
    | throwError "expected packed numeral"
  return mkNatLit v

-- Extract candidate blocks for numbered_file. Its whole-file sum is unchanged.
open Lean Elab Command in
local elab_rules : command
  | `(computed $x:ident : Nat := part $i:num) => do
    let ns ← getCurrNamespace
    let packed := mkPrivateName (← getEnv) (ns ++ `packedWrites)
    let .ok (.lit (.natVal n)) := Lean.Kernel.whnf (← getEnv) {} (mkConst packed)
      | throwError "expected packed numeral"
    let v := (n >>> (512*i.getNat)) % 2^512
    liftTermElabM do
      addDecl (.defnDecl {
        name := ns ++ x.getId, levelParams := [], type := mkConst ``Nat
        value := mkNatLit v, hints := .abbrev, safety := .safe })

-- Delay the part equations until numbered_file has proved Same for each block.
-- The final reduction now reads digits from whole instead of scanning writes.
open Lean Elab Command in
local elab "prove_parts " n:num : command => liftTermElabM do
  let ns ← getCurrNamespace
  let ws ← Term.elabTerm (← `($(mkIdent `shape).1.2)) none
  let ws ← instantiateMVars ws
  for i in [:((n.getNat + 63) / 64)] do
    let x := ns ++ .mkSimple s!"part{i}"
    let v := mkConst x
    let same := mkConst (ns ++ .mkSimple s!"same{i}")
    let lhs ← Term.elabTerm (← `($(mkIdent `part) $(quote i))) none
    let type ← Lean.Meta.mkEq (← instantiateMVars lhs) v
    let value := mkApp6 (mkConst ``block_eq) ws (mkNatLit i) (mkConst (ns ++ `whole)) v same
      (← Lean.Meta.mkEqRefl v)
    addDecl (.thmDecl {name := x.appendAfter "_is", levelParams := [], type, value})

both_examples
private def pieces : {x : Nat × List (Nat × ByteArray) // own = paint x.1 x.2} := ⟨(_,_),rfl⟩
private def packedWrites : Nat := packed_candidate pieces.1.2
numbered_file own 8544
prove_parts 8544
end_examples

end LinkReference.Equivalence.DriverPositiveExample
