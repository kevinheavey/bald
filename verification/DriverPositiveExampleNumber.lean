import DriverPositiveExampleImage

/-! Give cbv random access to the bytes of the written file. -/
namespace LinkReference.Equivalence.DriverPositiveExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SystemLink.Meaning
open DriverRouteEvidence.Witness (args stateOf j1 job_ given plugged words src o1)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
open SparseFile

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
    let data := b.data.toList.foldr (fun c n => c.toNat + 256*n) 0
    acc % (1 <<< lo) + (data <<< lo) + ((acc >>> hi) <<< hi)) 0

open Lean Elab Term in
local elab "packed_candidate " ws:term : term => do
  let e ← elabTerm (← `(pack $ws)) none
  let .ok (.lit (.natVal v)) := Lean.Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e)
    | throwError "expected packed numeral"
  return mkNatLit v

-- Specialize only the block computations emitted by numbered_file.
-- Its whole-file sum and the independent Same checks are unchanged.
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
