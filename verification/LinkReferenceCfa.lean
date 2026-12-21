import LinkReferenceDwarfEval

/-! Decode the x86-64 call-frame instructions following a zR or zPLR
augmentation. Both supported CIEs have code alignment 1, data alignment
-8 and return-address column 16. A zero operand is part of its instruction,
even at the end of a record. Only standalone DW_CFA_nop disappears. -/
namespace LinkReference.Frames.Cfa

inductive Rule where
  | undefined
  | same
  | slot (offset : Int)
  | value (offset : Int)
  | register (source : Nat)
  | expression (code : Dwarf.Code)
  | valueExpression (code : Dwarf.Code)
deriving DecidableEq, Repr

inductive Op where
  | nop
  | advance (delta : Nat)
  | define (base : Nat) (offset : Int)
  | defExpression (code : Dwarf.Code)
  | base (reg : Nat)
  | adjust (offset : Int)
  | save (reg : Nat) (rule : Rule)
  | restore (reg : Nat)
  | push
  | pop
  | args (size : Nat)
deriving DecidableEq, Repr

private def factored (bs : List Nat) : Option (Int × List Nat) := do
  let (n,tail) ← signed bs
  return (-8*n,tail)

private def column (bs : List Nat) (f : Nat → Op) : Option (Op × List Nat) := do
  let (r,tail) ← unsigned bs
  return (f r,tail)

private def offset (bs : List Nat) (r : Nat) (value signed : Bool) : Option (Op × List Nat) := do
  let (off,tail) ← if signed then factored bs else do
    let (n,tail) ← unsigned bs
    pure ((-8 : Int)*n,tail)
  return (.save r (if value then .value off else .slot off),tail)

private def next : List Nat → Option (Op × List Nat)
  | [] => none
  | 0 :: bs => some (.nop,bs)
  | 2 :: a :: bs => some (.advance a,bs)
  | 3 :: a :: b :: bs => some (.advance (a+256*b),bs)
  | 4 :: a :: b :: c :: d :: bs => some (.advance (a+256*b+65536*c+16777216*d),bs)
  | 6 :: bs => column bs .restore
  | 7 :: bs => column bs (fun r => .save r .undefined)
  | 8 :: bs => column bs (fun r => .save r .same)
  | 9 :: bs => do
    let (r,more) ← unsigned bs
    column more (fun a => .save r (.register a))
  | 10 :: bs => some (.push,bs)
  | 11 :: bs => some (.pop,bs)
  | 12 :: bs => do
    let (r,more) ← unsigned bs
    column more (fun n => .define r n)
  | 13 :: bs => column bs .base
  | 14 :: bs => column bs (fun n => .adjust n)
  | 15 :: bs => do
    let (code,tail) ← Dwarf.block false bs
    return (.defExpression code,tail)
  | 16 :: bs => do
    let (r,more) ← unsigned bs
    let (code,tail) ← Dwarf.block true more
    return (.save r (.expression code),tail)
  | 22 :: bs => do
    let (r,more) ← unsigned bs
    let (code,tail) ← Dwarf.block true more
    return (.save r (.valueExpression code),tail)
  | 18 :: bs => do
    let (r,more) ← unsigned bs
    let (n,tail) ← factored more
    return (.define r n,tail)
  | 19 :: bs => do
    let (n,tail) ← factored bs
    return (.adjust n,tail)
  | 0x2e :: bs => column bs .args
  | tag :: bs => do
    if tag ≥ 0xc0 then return (.restore (tag-0xc0),bs)
    if tag ≥ 0x80 then return ← offset bs (tag-0x80) false false
    if tag ≥ 0x40 then return (.advance (tag-0x40),bs)
    guard (tag = 5 ∨ tag = 17 ∨ tag = 20 ∨ tag = 21)
    let (r,more) ← unsigned bs
    offset more r (tag ≥ 20) (tag == 17 || tag == 21)

private def parse : Nat → List Nat → List Op → Option (List Op)
  | _, [], ops => some ops.reverse
  | 0, _ :: _, _ => none
  | fuel+1, b :: bs, ops => do
    let (op,rest) ← next (b :: bs)
    parse fuel rest (if op = .nop then ops else op :: ops)

/-- Decode through the end of the record, including instructions beyond
the PC being queried. A relocatable set_loc still needs image context. -/
def decode (bytes : List Nat) : Option (List Op) := do
  guard (bytes.all (· < 256))
  parse bytes.length bytes []

/-- The static zR reader keeps the initial zero augmentation length in
the record. An LSDA-bearing zPLR record needs its four-byte pointer
checked separately before decoding the remaining instructions. -/
def program : List Nat → Option (List Op)
  | 0 :: bytes => decode bytes
  | _ => none

end LinkReference.Frames.Cfa
