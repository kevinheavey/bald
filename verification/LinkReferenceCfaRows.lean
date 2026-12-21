import LinkReferenceCfa

/-! The x86-64 CIE fixes the initial CFA and saved RIP. A change of
location closes one row. Restoring a remembered set of register rules
must never rewind the instruction location. -/
namespace LinkReference.Frames.Cfa

structure Row where
  base : Nat := 7
  offset : Int := 8
  frame : Option Dwarf.Code := none
  saved : List (Nat × Rule) := [(16,.slot (-8))]
deriving DecidableEq, Repr

def initial : Row := {}

def Row.rule (r : Row) (reg : Nat) : Rule :=
  (r.saved.lookup reg).getD .undefined

def Row.save (r : Row) (reg : Nat) (rule : Rule) : Row :=
  {r with saved := (reg,rule) :: r.saved}

structure State where
  pc : Nat := 0
  row : Row := initial
  stack : List Row := []
  prior : List (Nat × Row) := []
deriving Repr

def State.rows (s : State) := (s.pc,s.row) :: s.prior

def step (s : State) : Op → Option State
  | .nop | .args _ | .advance 0 => some s
  | .advance (k+1) => some {s with pc := s.pc+k+1, prior := s.rows}
  | .define reg n => some {s with row := {s.row with base := reg, offset := n, frame := none}}
  | .defExpression code => some {s with row := {s.row with frame := some code}}
  | .base reg => if s.row.frame.isSome then none else some {s with row := {s.row with base := reg}}
  | .adjust n => if s.row.frame.isSome then none else some {s with row := {s.row with offset := n}}
  | .save reg rule => some {s with row := s.row.save reg rule}
  | .restore reg => some {s with row := s.row.save reg (initial.rule reg)}
  | .push => some {s with stack := s.row :: s.stack}
  | .pop => match s.stack with
    | [] => none
    | r :: rs => some {s with row := r, stack := rs}

def interpret (ops : List Op) (len : Nat) : Option State := do
  let s ← ops.foldlM step {}
  guard (s.pc ≤ len)
  return s

/-- Rows are stored in decreasing order. At a location advance the new
rule applies at the exact target offset, through the next advance. -/
def State.find (s : State) (pc : Nat) := s.rows.find? (·.1 ≤ pc)

def lookup (ops : List Op) (len pc : Nat) : Option Row := do
  guard (pc < len)
  let s ← interpret ops len
  return (← s.find pc).2

def shifted (base : Nat) (offset : Int) : Option Nat := do
  let n := (base : Int)+offset
  guard (0 ≤ n ∧ n < 2^64)
  return n.toNat

def Row.cfa (r : Row) (registers memory : Words) : Option Nat := do
  if let some code := r.frame then return ← Dwarf.eval code ⟨registers,memory,none⟩
  shifted (← registers r.base) r.offset

/-- Register columns refer to the callee's registers. Memory is a
partial read of an eight-byte word, indexed by its byte address. -/
def recover (registers memory : Words) (cfa reg : Nat) : Rule → Option Nat
  | .undefined => none
  | .same => registers reg
  | .register source => registers source
  | .slot n => do memory (← shifted cfa n)
  | .value n => shifted cfa n
  | .expression code => do memory (← Dwarf.eval code ⟨registers,memory,some cfa⟩)
  | .valueExpression code => Dwarf.eval code ⟨registers,memory,some cfa⟩

def Row.caller (r : Row) (registers memory : Words) : Option (Nat × Nat) := do
  let sp ← r.cfa registers memory
  let ip ← recover registers memory sp 16 (r.rule 16)
  return (sp,ip)

end LinkReference.Frames.Cfa
