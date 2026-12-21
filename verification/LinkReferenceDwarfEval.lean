import LinkReferenceDwarf

/-! Evaluate a DWARF expression against one x86-64 register and memory
snapshot. Arithmetic wraps at the address width. Reads are partial,
and an invalid shift, zero divisor or exhausted loop budget fails. -/
namespace LinkReference.Frames.Cfa.Dwarf

def unary (a : Nat) : Unary → Nat
  | .abs => word (extend a 8).natAbs
  | .neg => word (-(a : Int))
  | .inv => a ^^^ (2^64-1)
  | .add k => (a+k) % 2^64

def bit (p : Bool) := if p then 1 else 0

def binary (a b : Nat) : Binary → Option Nat
  | .and => some (a &&& b)
  | .or => some (a ||| b)
  | .xor => some (a ^^^ b)
  | .add => some ((a+b) % 2^64)
  | .sub => some (word ((a : Int)-b))
  | .mul => some ((a*b) % 2^64)
  | .div => if b == 0 then none else some (word ((extend a 8).tdiv (extend b 8)))
  | .mod => if b == 0 then none else some (a%b)
  | .shl => if b < 64 then some ((a <<< b) % 2^64) else none
  | .shr => if b < 64 then some (a >>> b) else none
  | .shra => if b < 64 then some (word (extend a 8 / 2^b)) else none
  | .eq => some (bit (a == b))
  | .ge => some (bit (extend a 8 ≥ extend b 8))
  | .gt => some (bit (extend a 8 > extend b 8))
  | .le => some (bit (extend a 8 ≤ extend b 8))
  | .lt => some (bit (extend a 8 < extend b 8))
  | .ne => some (bit (a != b))

structure Snapshot where
  regs : Words
  memory : Words
  cfa : Option Nat

def Snapshot.initial (s : Snapshot) := s.cfa.toList

/-- The right operand of a binary operation is on top. The input
memory function gives the eight-byte little-endian word at any
available byte address, so shorter dereferences take its low bytes. -/
def step (s : Snapshot) (pc : Nat) (stack : List Nat) (op : Instr) :
    Option (Nat × List Nat) := do
  match op, stack with
  | .push n, xs => return (pc+1,n::xs)
  | .breg r n, xs => return (pc+1,word ((← s.regs r : Nat)+n)::xs)
  | .frame, xs => return (pc+1,(← s.cfa)::xs)
  | .pick i, xs => return (pc+1,(← xs[i]?)::xs)
  | .drop, _::xs => return (pc+1,xs)
  | .swap, a::b::xs => return (pc+1,b::a::xs)
  | .rot, a::b::c::xs => return (pc+1,b::c::a::xs)
  | .unary f, a::xs => return (pc+1,unary a f::xs)
  | .binary f, b::a::xs => return (pc+1,(← binary a b f)::xs)
  | .deref n, p::xs =>
    guard (0 < n ∧ n ≤ 8 ∧ p+n ≤ 2^64)
    return (pc+1,(← s.memory p) % 256^n :: xs)
  | .jump true t, a::xs => return (if a == 0 then pc+1 else t,xs)
  | .jump false t, xs => return (t,xs)
  | .nop, xs => return (pc+1,xs)
  | _, _ => none

def run (code : Code) (s : Snapshot) : Nat → Nat → List Nat → Option Nat
  | 0, _, _ => none
  | k+1, pc, stack => do
    guard (stack.length ≤ 64)
    if pc == code.size then return ← stack.head?
    let op ← code[pc]?
    let (next,after) ← step s pc stack op
    run code s k next after

def eval (code : Code) (s : Snapshot) : Option Nat :=
  run code s (64*code.size+1) 0 s.initial

end LinkReference.Frames.Cfa.Dwarf
