import SystemImportWrites
import VerifiedSparseNumber

/-! The file as one number. -/
namespace SystemImport
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SparseFile
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

-- The public rows_is and packed_is equations mention these private names.
private def compress (ws : List (Nat × ByteArray)) := VerifiedSparseNumber.compress ws
private def pack (ws : List (Nat × Nat × Nat)) : Nat := VerifiedSparseNumber.pack ws

section
open Lean Elab Command
open scoped VerifiedSparseNumber
reach digits_eq checks_eq bound from VerifiedSparseNumber in VerifiedSparseNumber

-- Keep both independent checks of every block. Use kernel conversion for
-- the closed Nat and Bool equalities instead of elaborating a decision
-- procedure for each one. Preserve the original auxiliary declarations.
private def verifyBlock (x : Ident) (i : NumLit) (partName : Option Ident) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let name := ns ++ x.getId
  let offset ← `(64*$i)
  liftTermElabM do
    let add := fun (name : Lean.Name) (type value : Expr) =>
      addDecl (.thmDecl {name, levelParams := [], type, value})
    let lo ← instantiateMVars (← Term.elabTermAndSynthesize offset (some (mkConst ``Nat)))
    let rows := mkConst (ns ++ `HotImportNumber.rows_is)
    let ps := mkApp (mkConst ``List.range) (mkNatLit 64)
    let n := mkNatLit i.getNat
    -- The right side of the imported lemma is the full 64-byte
    -- computation. The kernel must reduce it to the expected value.
    let check := fun (base : Lean.Name) (p expected : Expr) => do
      let some (_,_,rhs) := (← Meta.inferType p).eq? | throwError "expected a block equality"
      let aux := base ++ `_proof_1_1
      add aux (← Meta.mkEq rhs expected) (← Meta.mkEqRefl expected)
      pure (mkConst aux)
    match partName with
    | some v =>
      let value := mkConst (ns ++ v.getId)
      let p ← Meta.mkAppM ``digits_eq #[rows, lo, ps, mkConst ``bound]
      let proof ← check name p value
      add name (← Meta.mkEq (mkApp (mkConst (ns ++ `part)) n) value) (← Meta.mkEqTrans p proof)
    | none =>
      let p ← Meta.mkAppM ``checks_eq #[rows, lo, mkConst (ns ++ `whole), ps, mkConst ``bound]
      let checked := mkPrivateName (← getEnv) (name.appendAfter "_checked")
      let proof ← check checked p (mkConst ``Bool.true)
      add checked (← Meta.inferType proof) proof
      let type := mkApp (mkConst (ns ++ `Same)) n
      let aux := name ++ `_proof_1_1
      add aux type (← Meta.mkEqTrans p (mkConst checked))
      add name type (mkConst aux)

local elab_rules : command
  | `(theorem $x:ident : part $i:num = $v:ident := by $_:tacticSeq) => verifyBlock x i (some v)
  | `(theorem $x:ident : Same $i:num := by decide +kernel) => verifyBlock x i none

numbered_file own 13440
end
end SystemImport
