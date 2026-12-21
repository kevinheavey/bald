import LinkCfi

/-! Bytecode used by x86-64 DW_CFA_{def_cfa_,val_,}expression.
Branch displacements count bytes from the end of the operand. Decode
the entire block first so a branch can never select part of a LEB or
run into the next call-frame instruction. -/
namespace LinkReference.Frames.Cfa

abbrev Words := Nat → Option Nat

private def leb (signed : Bool) : Nat → List Nat → Option (Int × List Nat)
  | 0, _ | _, [] => none
  | n+1, b :: bs => do
    if b < 128 then
      return (if signed && b ≥ 64 then (b : Int)-128 else b, bs)
    let (hi,tail) ← leb signed n bs
    return ((b : Int)-128+128*hi,tail)

def unsigned (bs : List Nat) : Option (Nat × List Nat) := do
  let (n,tail) ← leb false 10 bs
  guard (n < 2^64)
  return (n.toNat,tail)

def signed (bs : List Nat) : Option (Int × List Nat) := do
  let (n,tail) ← leb true 10 bs
  guard (-(2^63) ≤ n ∧ n < 2^63)
  return (n,tail)

namespace Dwarf

inductive Unary where
  | abs | neg | inv | add (n : Nat)
deriving DecidableEq, Repr

inductive Binary where
  | and | div | sub | mod | mul | or | add | shl | shr | shra | xor
  | eq | ge | gt | le | lt | ne
deriving DecidableEq, Repr

inductive Instr where
  | push (n : Nat)
  | breg (reg : Nat) (offset : Int)
  | frame
  | deref (width : Nat)
  | pick (index : Nat)
  | drop | swap | rot
  | unary (op : Unary)
  | binary (op : Binary)
  | jump (conditional : Bool) (target : Nat)
  | nop
deriving DecidableEq, Repr

abbrev Code := Array Instr

def word (n : Int) := (n % 2^64).toNat

def extend (n bytes : Nat) : Int :=
  if n < 2^(8*bytes-1) then n else (n : Int)-2^(8*bytes)

private def constant (bs : List Nat) (width : Nat) (negative : Bool) :
    Option (Instr × List Nat) := do
  guard (width ≤ bs.length)
  let n := Relr.value (bs.take width)
  return (.push (if negative then word (extend n width) else n),bs.drop width)

private def simple : Nat → Option Instr
  | 0x06 => some (.deref 8)
  | 0x12 => some (.pick 0)
  | 0x13 => some .drop
  | 0x14 => some (.pick 1)
  | 0x16 => some .swap
  | 0x17 => some .rot
  | 0x19 => some (.unary .abs)
  | 0x1a => some (.binary .and)
  | 0x1b => some (.binary .div)
  | 0x1c => some (.binary .sub)
  | 0x1d => some (.binary .mod)
  | 0x1e => some (.binary .mul)
  | 0x1f => some (.unary .neg)
  | 0x20 => some (.unary .inv)
  | 0x21 => some (.binary .or)
  | 0x22 => some (.binary .add)
  | 0x24 => some (.binary .shl)
  | 0x25 => some (.binary .shr)
  | 0x26 => some (.binary .shra)
  | 0x27 => some (.binary .xor)
  | 0x29 => some (.binary .eq)
  | 0x2a => some (.binary .ge)
  | 0x2b => some (.binary .gt)
  | 0x2c => some (.binary .le)
  | 0x2d => some (.binary .lt)
  | 0x2e => some (.binary .ne)
  | 0x96 => some .nop
  | 0x9c => some .frame
  | _ => none

private def next (pc tag : Nat) (bs : List Nat) : Option (Instr × List Nat) := do
  if tag == 3 then return ← constant bs 8 false
  if 8 ≤ tag && tag < 16 then return ← constant bs (2^((tag-8)/2)) (tag%2 == 1)
  if tag == 0x10 || tag == 0x23 then
    let (n,tail) ← unsigned bs
    return (if tag == 0x10 then .push n else .unary (.add n),tail)
  if tag == 0x11 then
    let (n,tail) ← signed bs
    return (.push (word n),tail)
  if tag == 0x15 || tag == 0x94 then
    let n :: tail := bs | none
    if tag == 0x15 then return (.pick n,tail)
    guard (0 < n ∧ n ≤ 8)
    return (.deref n,tail)
  if tag == 0x28 || tag == 0x2f then
    let lo :: hi :: tail := bs | none
    let target := (pc : Int)+3+extend (lo+256*hi) 2
    guard (0 ≤ target)
    return (.jump (tag == 0x28) target.toNat,tail)
  if 0x30 ≤ tag && tag < 0x50 then return (.push (tag-0x30),bs)
  if (0x70 ≤ tag && tag < 0x90) || tag == 0x92 then
    let (reg,rest) ← if tag == 0x92 then unsigned bs else pure (tag-0x70,bs)
    let (n,tail) ← signed rest
    return (.breg reg n,tail)
  return (← simple tag,bs)

private def parse : Nat → Nat → List Nat → List (Nat × Instr) → Option (List (Nat × Instr))
  | _, _, [], acc => some acc.reverse
  | 0, _, _::_, _ => none
  | fuel+1, pc, b::bs, acc => do
    let (op,tail) ← next pc b bs
    parse fuel (pc+1+(bs.length-tail.length)) tail ((pc,op)::acc)

/-- Minimum number of input words and number of output words used
to check both successors of a conditional before evaluation. -/
def effect : Instr → Nat × Nat
  | .push _ | .breg .. | .frame => (0,1)
  | .pick i => (i+1,i+2)
  | .drop | .jump true _ => (1,0)
  | .swap => (2,2)
  | .rot => (3,3)
  | .deref _ | .unary _ => (1,1)
  | .binary _ => (2,1)
  | .nop | .jump false _ => (0,0)

def successors (pc : Nat) : Instr → List Nat
  | .jump true t => [pc+1,t]
  | .jump false t => [t]
  | _ => [pc+1]

/-- Each reachable instruction has one incoming stack height. The
work list has at most two new entries per instruction. -/
def heights (code : Code) : Nat → List (Nat × Nat) → List (Nat × Nat) → Bool
  | _, [], seen => seen.any (·.1 == code.size)
  | 0, _::_, _ => false
  | k+1, (pc,n)::todo, seen =>
    if let some prior := seen.lookup pc then prior == n && heights code k todo seen
    else if n > 64 then false
    else if pc == code.size then n != 0 && heights code k todo ((pc,n)::seen)
    else match code[pc]? with
      | none => false
      | some op =>
        let (take,give) := effect op
        let more := (successors pc op).map (·,n-take+give)
        take ≤ n && heights code k (more ++ todo) ((pc,n)::seen)

/-- In CFA expressions there is no previous CFA. In the two register
rules it is the initial word on the expression stack. -/
def decode (withCfa : Bool) (bs : List Nat) : Option Code := do
  guard (!bs.isEmpty && bs.all (· < 256))
  let ops ← parse bs.length 0 bs []
  let starts := ops.map Prod.fst ++ [bs.length]
  let code ← ops.mapM fun (_,op) => do
    match op with
    | .jump c addr =>
      guard (starts.contains addr)
      return Instr.jump c (starts.idxOf addr)
    | .frame => guard withCfa; return op
    | _ => return op
  guard (heights code.toArray (2*code.length+1) [(0,if withCfa then 1 else 0)] [])
  return code.toArray

def block (withCfa : Bool) (bs : List Nat) : Option (Code × List Nat) := do
  let (n,body) ← unsigned bs
  guard (n ≤ body.length)
  return (← decode withCfa (body.take n),body.drop n)

end Dwarf
end LinkReference.Frames.Cfa
