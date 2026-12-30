import MachoLinkClaim
import Lean
/-! Values of the Lean linker as terms. An example runs compiled code once, and then proves what it needs of the results without it. -/
open Lean Elab Command Term Meta MachoLink
namespace MachoLink.Quote
instance : ToExpr ByteArray where
  toExpr b := mkApp (Lean.mkConst ``ByteArray.mk) (toExpr b.data)
  toTypeExpr := Lean.mkConst ``ByteArray
deriving instance ToExpr for Arch
deriving instance ToExpr for Platform
deriving instance ToExpr for Location
deriving instance ToExpr for Symbol
deriving instance ToExpr for Target
deriving instance ToExpr for FixupKind
/-- A map by names as a list, so that the kernel need not hash strings. -/
def named {β : Type} (l : List (String × β)) : Std.HashMap String β := l.foldr (fun e m => m.insert e.1 e.2) {}
theorem named_get {β : Type} (l : List (String × β)) (k : String) : (named l)[k]? = (l.find? fun e => e.1 == k).map (·.2) := by
  induction l with
  | nil => simp [named]
  | cons e l ih =>
    have : named (e :: l) = (named l).insert e.1 e.2 := rfl
    rw [this,Std.HashMap.getElem?_insert,ih,List.find?_cons]
    cases e.1 == k <;> rfl
instance {β : Type} [ToExpr β] : ToExpr (Std.HashMap String β) where
  toExpr m := mkApp2 (Lean.mkConst ``named) (toTypeExpr β) (toExpr m.toList)
  toTypeExpr := mkApp4 (Lean.mkConst ``Std.HashMap [.zero,.zero]) (Lean.mkConst ``String) (toTypeExpr β)
    (mkApp2 (Lean.mkConst ``instBEqOfDecidableEq [.zero]) (Lean.mkConst ``String) (Lean.mkConst ``instDecidableEqString)) (Lean.mkConst ``instHashableString)
instance : ToExpr MachoLink.Fixup where
  toExpr x := mkApp6 (Lean.mkConst ``CoreLink.Fixup.mk) (Lean.mkConst ``FixupKind) (Lean.mkConst ``Target) (toExpr x.offset) (toExpr x.kind) (toExpr x.target) (toExpr x.addend)
  toTypeExpr := mkApp2 (Lean.mkConst ``CoreLink.Fixup) (Lean.mkConst ``FixupKind) (Lean.mkConst ``Target)
deriving instance ToExpr for MachoLink.Section
deriving instance ToExpr for DataInCode
deriving instance ToExpr for FrameRecord
deriving instance ToExpr for ObjectFile
deriving instance ToExpr for LibraryExport
deriving instance ToExpr for Loading
deriving instance ToExpr for Kind
deriving instance ToExpr for Request
deriving instance ToExpr for Options
deriving instance ToExpr for Library
deriving instance ToExpr for Linked
deriving instance ToExpr for Claim
deriving instance ToExpr for Origin
deriving instance ToExpr for Provider
deriving instance ToExpr for Offered
deriving instance ToExpr for Referent
deriving instance ToExpr for Atom
deriving instance ToExpr for Piece
deriving instance ToExpr for Function
deriving instance ToExpr for Pieces
deriving instance ToExpr for CoreLink.Choice
deriving instance ToExpr for CoreLink.Global
deriving instance ToExpr for CoreLink.Table
deriving instance ToExpr for Resolved
deriving instance ToExpr for Job
deriving instance ToExpr for Dependency
deriving instance ToExpr for Entry
deriving instance ToExpr for CoreLink.Region
deriving instance ToExpr for Segment
deriving instance ToExpr for OutputSection
deriving instance ToExpr for Auth
deriving instance ToExpr for Stage
deriving instance ToExpr for Word
deriving instance ToExpr for Pointer
deriving instance ToExpr for ExportTarget
deriving instance ToExpr for Export
deriving instance ToExpr for Place
deriving instance ToExpr for OutputSymbol
deriving instance ToExpr for Indirect
deriving instance ToExpr for MachoLink.Table
deriving instance ToExpr for Unwind
deriving instance ToExpr for Signature
deriving instance ToExpr for View
deriving instance ToExpr for Runtime.Blob
deriving instance ToExpr for Runtime.Header
deriving instance ToExpr for Runtime.Found
deriving instance ToExpr for Runtime.Compact.Row
deriving instance ToExpr for Runtime.Table
deriving instance ToExpr for Runtime.Compact.Index
deriving instance ToExpr for Runtime.Frames.Frame
deriving instance ToExpr for Runtime.Frames.Record
deriving instance ToExpr for Runtime.Tables
deriving instance ToExpr for Runtime.Descriptor
deriving instance ToExpr for Runtime.Threads
deriving instance ToExpr for Runtime.Directory
deriving instance ToExpr for Runtime.Contents
deriving instance ToExpr for Meaning.Choice
deriving instance ToExpr for Meaning.Image

instance {α : Type} [ToExpr α] : ToExpr (CoreLink.Result α) where
  toExpr
    | .ok x => mkApp3 (Lean.mkConst ``Except.ok [.zero,.zero]) (Lean.mkConst ``String) (toTypeExpr α) (toExpr x)
    | .error e => mkApp3 (Lean.mkConst ``Except.error [.zero,.zero]) (Lean.mkConst ``String) (toTypeExpr α) (toExpr e)
  toTypeExpr := mkApp2 (Lean.mkConst ``Except [.zero,.zero]) (Lean.mkConst ``String) (toTypeExpr α)

/-- `run_code x : T := t` defines `x` as what compiled code computes for `t`, and proves nothing about that. -/
syntax "run_code " ident " : " term " := " term : command
elab_rules : command
  | `(run_code $x : $type := $t) => liftTermElabM do
    let ty ← instantiateMVars (← elabType type)
    let e ← elabTermEnsuringType t ty
    synthesizeSyntheticMVarsNoPostponing
    let v ← unsafe evalExpr Expr (Lean.mkConst ``Expr) (← mkAppM ``toExpr #[← instantiateMVars e])
    addDecl (.defnDecl {name := (← getCurrNamespace) ++ x.getId,levelParams := [],type := ty,value := v,hints := .abbrev,safety := .safe})
/-- Closes an equation by the kernel's evaluation alone. -/
elab "by_kernel" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (_,a,_) := t.eq? | throwError "not an equation"
  let n ← Lean.mkAuxDeclName `evaluated
  addDecl (.thmDecl {name := n,levelParams := [],type := t,value := ← mkEqRefl a})
  g.assign (Lean.mkConst n)
/-- The file of `n` bytes that are the digits of `whole`, the first one lowest. As an array it would cost gigabytes to read. -/
def file (n whole : Nat) : ByteArray := ⟨((List.range n).map fun p => UInt8.ofNat (whole >>> (8*p) % 256)).toArray⟩
theorem file_size (n whole : Nat) : (file n whole).size = n := by simp [file,ByteArray.size]
end MachoLink.Quote
