import SystemLinkAudit

/-! How x86-64 code finds a thread-local variable by way of the GOT, and what the words there ask of
the loader. This only looks at a finished file, so it is the same for every linker. -/
namespace SystemLink.Thread
open Relr.Elf

/-- The ways in which code finds a variable from an entry of the GOT. -/
inductive Way where
  /-- `__tls_get_addr` gets a module and an offset in its block. -/
  | general
  /-- The entry has the offset from the thread pointer. -/
  | initial
  /-- The code of a descriptor gets its argument. -/
  | descriptor
  deriving DecidableEq, Repr

/-- A place in thread-local storage that an entry asks for. -/
inductive Variable where
  /-- The loader searches for the name of this symbol row, and adds a number. -/
  | named (row addend : Nat)
  /-- An offset in the block of this file. -/
  | own (offset : Nat)
  deriving DecidableEq, Repr

def Variable.byName : Variable → Bool
  | .named .. => true
  | .own _ => false

variable (v : View) (b : ByteArray)

/-- The loader writes the whole word or leaves it alone. -/
def Quiet (a : Nat) : Prop := v.sites[a]? = none → ∀ s ∈ v.writes b, s.1+s.2 ≤ a ∨ a+8 ≤ s.1

/-- A program knows the number of its module, which is one. -/
def Self (program : Bool) : Option View.Word → Prop
  | some (.module 0) => True
  | some (.fixed 1) => program = true
  | _ => False

instance (program : Bool) (w : Option View.Word) : Decidable (Self program w) := by unfold Self; split <;> infer_instance

/-- The words of the entry at `p` ask for this variable. The block of a program starts `gap` bytes below
the thread pointer. -/
def Asks (program : Bool) (gap : Nat) (w : Way) (p : Nat) : Variable → Prop
  | .named row a => row ≠ 0 ∧ match w with
    | .general => v.word b p = some (.module row) ∧ v.word b (p+8) = some (.block row a)
    | .initial => v.word b p = some (.thread row a)
    | .descriptor => ∃ e ∈ v.sites[p]?, v.machine.request e.code = some .descriptor ∧ e.row = row ∧ e.addend = a
  | .own off => match w with
    | .general => Self program (v.word b p) ∧ v.word b (p+8) = some (.fixed off)
    | .initial => v.word b p = some (.thread 0 off) ∨ program = true ∧ ∃ n ∈ (match v.word b p with
        | some (.fixed n) => some n
        | _ => none), (n+gap) % 2^64 = off % 2^64
    | .descriptor => ∃ e ∈ v.sites[p]?, v.machine.request e.code = some .descriptor ∧ e.row = 0 ∧ e.addend = off

instance (program : Bool) (gap : Nat) (w : Way) (p : Nat) (x : Variable) : Decidable (Asks v b program gap w p x) := by
  cases x <;> cases w <;> (simp only [Asks]; infer_instance)

/-- The variable that an entry asks for, if it is a valid one. -/
def asked (gap : Nat) (w : Way) (p : Nat) : Option Variable :=
  match w with
  | .general => match v.word b p, v.word b (p+8) with
    | some (.module (row+1)), some (.block _ a) => some (.named (row+1) a)
    | _, some (.fixed off) => some (.own off)
    | _, _ => none
  | .initial => match v.word b p with
    | some (.thread 0 off) => some (.own off)
    | some (.thread row a) => some (.named row a)
    | some (.fixed n) => some (.own ((n+gap) % 2^64))
    | _ => none
  | .descriptor => (v.sites[p]?).map fun e => if e.row == 0 then .own e.addend else .named e.row e.addend

end SystemLink.Thread
