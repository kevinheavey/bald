import Std

/-! The decision tree of the freed loop in elf-replace apply. The MIR
checker follows the two tests of executable separately, including the
branch which bypasses clears. Leaf calls use the size of the current row. -/
namespace IncrementalElf.Apply.Mir

inductive Machine where
  | x86 | arm | riscv
  deriving DecidableEq

def trap : Machine → UInt8
  | .x86 => 204
  | .arm | .riscv => 0

def clears : Option Nat → Bool
  | some 1 | some 2 | some 3 | some 4 => true
  | _ => false

inductive Test where
  | executable | clears
  deriving DecidableEq, Repr

inductive Fill where
  | trap | literal (b : UInt8)
  deriving DecidableEq, Repr

inductive Tree where
  | branch (test : Test) (yes no : Tree)
  | put (fill : Fill)
  | skip
  deriving DecidableEq, Repr

def body : Tree :=
  let send := Tree.branch .executable (.put .trap) (.put (.literal 0))
  .branch .executable send (.branch .clears send .skip)

def Tree.eval (exec : Bool) (clear : Unit → Bool) (machine : Machine) : Tree → Option UInt8
  | .skip => none
  | .put .trap => some (trap machine)
  | .put (.literal b) => some b
  | .branch test yes no =>
    let take := match test with
      | .executable => exec
      | .clears => clear ()
    if take then yes.eval exec clear machine else no.eval exec clear machine

theorem decision (exec : Bool) (clear : Unit → Bool) (machine : Machine) :
    body.eval exec clear machine =
      if exec || clear () then some (if exec then trap machine else 0) else none := by
  cases exec <;> simp [body,Tree.eval]

#print axioms decision
end IncrementalElf.Apply.Mir
