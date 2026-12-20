import LinkResolveContract
import LinkRepair

/-! One ordinary symbolic relocation. Both the byte-level reference
linker and the proof over Aeneas's two generated functions import these
definitions to reason about the same field. -/
namespace LinkReference
open LinkLayout LinkResolve Relr.Store

/-- Absence, a duplicate and failure of the eventual store are different
outcomes. In particular there is no implicit store to address zero. -/
inductive Resolution (α : Type) where
  | missing
  | duplicate
  | resolved (result : α)

structure Operand where
  kind : Kind
  file : Nat
  size : Nat
  address : Nat
  offset : Nat
  addend : Int

def Operand.field (op : Operand) (symbol : Nat) : Field :=
  ⟨op.kind,op.file + op.offset,op.address + op.offset,symbol,op.addend⟩

def Operand.encode (op : Operand) (symbol : Nat) : Option Write :=
  let f := op.field symbol
  if op.kind.form.admit f.expression && decide (op.offset + f.width ≤ op.size)
    then some f.write else none

def Operand.relocate (op : Operand) (ds : List Defn) (address : Defn → Nat) (weakUndef : Bool) :
    Resolution (Option Write) :=
  if (spec ds).collision then .duplicate
  else match (spec ds).winner with
    | none => if weakUndef then .resolved (op.encode 0) else .missing
    | some d => .resolved (op.encode (address d))

theorem Operand.writer (op : Operand) (ordinary : op.kind ≠ .literal) (symbol : Nat) :
    LinkRepair.Mir.run op.kind op.file op.size op.address op.offset symbol op.addend =
      op.encode symbol :=
  LinkRepair.writer _ ordinary _ _ _ _ _ _

theorem selected_member {ds : List Defn} {d : Defn} (win : (spec ds).winner = some d) :
    d ∈ ds := by
  have first {xs : List Defn} (h : xs.head? = some d) : d ∈ xs := by
    cases xs <;> simp_all
  change (strong ds).head?.or ds.head? = some d at win
  cases h : (strong ds).head? with
  | none => rw [h] at win; exact first win
  | some x =>
    rw [h] at win
    cases win
    exact (List.mem_filter.mp (first h)).1

end LinkReference
