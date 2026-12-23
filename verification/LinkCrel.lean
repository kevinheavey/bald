import RelrElf

/-! ELF64 compact relocation streams. The header carries the count,
offset scale and addend policy. Changed fields use signed deltas,
including for the unsigned symbol and relocation type numbers. -/
namespace LinkCrel
open Relr.Elf

structure Record where
  offset : Nat
  symbol : Nat
  code : Nat
  addend : Nat
  deriving DecidableEq

structure Cursor where
  pos : Nat
  units : Nat := 0
  symbol : Nat := 0
  code : Nat := 0
  addend : Nat := 0

def explicit (header : Nat) := header &&& 4 != 0

/-- A signed result is represented modulo 2^64. At most one bit of
the last payload is available for a 64-bit LEB128 value. -/
def leb (b : ByteArray) (start : Nat) (signed : Bool) : Except String (Nat × Nat) := do
  let mut value := 0
  for i in [:10] do
    let some x := b[start+i]? | throw "truncated CREL LEB128"
    let low := x.toNat % 128
    if i == 9 then
      need (low == 0 || low == (if signed then 127 else 1)) "overflow in CREL LEB128"
    value := value + (low <<< (7*i))
    if x.toNat < 128 then
      if signed && low ≥ 64 && i < 9 then
        value := value + (2^64 - 2^(7*(i+1)))
      return (value % 2^64,start+i+1)
  throw "unterminated CREL LEB128"

def delta (b : ByteArray) (pos base bits : Nat) (changed : Bool) : Except String (Nat × Nat) := do
  if !changed then return (base,pos)
  let (d,next) ← leb b pos true
  return ((base+d) % 2^bits,next)

def read (b : ByteArray) (h : Nat) (c : Cursor) : Except String (Record × Cursor) := do
  let some x := b[c.pos]? | throw "missing CREL record"
  let first := x.toNat
  let flags := if explicit h then 3 else 2
  let (hi,pos) ← if first < 128 then pure (0,c.pos+1) else leb b (c.pos+1) false
  let advance := ((first % 128) >>> flags) + (hi <<< (7-flags))
  let units := (c.units + advance) % 2^64
  let (symbol,pos) ← delta b pos c.symbol 32 (first &&& 1 != 0)
  let (code,pos) ← delta b pos c.code 32 (first &&& 2 != 0)
  let (addend,pos) ← delta b pos c.addend 64 (explicit h && first &&& 4 != 0)
  let offset := (units <<< (h % 4)) % 2^64
  return (⟨offset,symbol,code,addend⟩,⟨pos,units,symbol,code,addend⟩)

def many (b : ByteArray) (h : Nat) :
    Nat → Cursor → List Record → Except String (List Record × Nat)
  | 0, c, acc => return (acc.reverse,c.pos)
  | n+1, c, acc => do
    let (x,next) ← read b h c
    many b h n next (x :: acc)

structure Table where
  hasAddends : Bool
  rows : List Record

def decode (b : ByteArray) : Except String Table := do
  let (h,start) ← leb b 0 false
  let n := h/8
  need (start+n ≤ b.size) "truncated CREL records"
  let (xs,stop) ← many b h n {pos := start} []
  need (stop == b.size) "trailing bytes in CREL table"
  return ⟨explicit h,xs⟩

end LinkCrel
