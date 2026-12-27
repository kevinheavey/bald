/-! Normal-return MIR fragment used by driver_post_apply.py. Registers hold values
or borrowed contents. A move can leave a dead register behind because rustc
checks initialization. Only local destinations are supported. In particular
an indirect store, a call outside this fragment, a missing edge or exhausted
fuel cannot produce a certificate of return. -/
namespace DriverPostApply.Mir

inductive Fn where
  | enabled | phase | report | apply

inductive Value (R D F : Type) where
  | scalar (n : Nat)
  | record (fields : List (Value R D F))
  | symbols (names : List String)
  | resolution (table : R)
  | discarded (rows : D)
  | folds (v : List F)
  | ok (v : Value R D F)
  | continueWith (v : Value R D F)
  | unit

inductive Expr where
  | read (reg : Nat) (fields : List Nat)
  | scalar (n : Nat)
  | unit | gc | newVec
  | pair (x y : Nat)
  | ok (reg : Nat)
  | okUnit
  | empty (reg : Nat)
  | branch (reg : Nat)
  | tag (reg : Nat) (fields : List Nat)

inductive Exit where
  | jump (pc : Nat)
  | switch (reg : Nat) (arms : List (Nat × Nat)) (other : Nat)
  | call (dst : Nat) (callee : Fn) (args : List Nat) (next : Nat)
  | ret

structure Block where
  writes : List (Nat × Expr)
  exit : Exit

abbrev Program := Fn → Nat → Option Block

variable {R D F : Type}
local notation "V" => Value R D F
abbrev Locals (R D F : Type) := Nat → Option (Value R D F)

def fields (v : V) : List Nat → Option V
  | [] => some v
  | i :: is => do
    let .record xs := v | none
    fields (← xs[i]?) is

def eval (s : Locals R D F) (e : Expr) : Option V := do
  match e with
  | .read r path => fields (← s r) path
  | .scalar n => some (.scalar n)
  | .unit | .gc => some .unit
  | .newVec => some (.folds [])
  | .pair a b => return .record [← s a, ← s b]
  | .ok r => return .ok (← s r)
  | .okUnit => some (.ok .unit)
  | .empty r =>
    let .symbols names ← s r | none
    return .scalar names.isEmpty.toNat
  | .branch r =>
    let .ok v ← s r | none
    return .continueWith v
  | .tag r path =>
    match ← fields (← s r) path with
    | .continueWith _ => some (.scalar 0)
    | .scalar n => some (.scalar n)
    | _ => none

def store (s : Locals R D F) (r : Nat) (v : V) : Locals R D F :=
  fun i => if i == r then some v else s i

def write (s : Locals R D F) (w : Nat × Expr) : Option (Locals R D F) := do
  return store s w.1 (← eval s w.2)

def frame (f : Fn) (args : List V) : Locals R D F
  | 0 => match f with | .phase => some .unit | _ => none
  | i+1 => args[i]?

/-- All supported callees have read-only effects on borrowed memory.
The timer's enabled arm reaches unsupported calls and must be excluded. -/
def run (p : Program) (f : Fn) : Nat → Nat → Locals R D F → Option (Locals R D F)
  | 0, _, _ => none
  | fuel+1, pc, s => do
    let b ← p f pc
    let t ← b.writes.foldlM write s
    match b.exit with
    | .ret => some t
    | .jump next => run p f fuel next t
    | .switch r arms other =>
      let .scalar n ← t r | none
      run p f fuel ((arms.lookup n).getD other) t
    | .call dst g args next =>
      let child ← run p g fuel 0 (frame g (← args.mapM t))
      run p f fuel next (store t dst (← child 0))

end DriverPostApply.Mir
