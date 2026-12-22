import LinkReferenceArch

/-! PowerPC64 little-endian instruction fields. Halfword relocations
point at the low half of an instruction or an ordinary data field.
The remaining instruction bytes stay in the literal stream. -/
namespace LinkReference.PPC64
open Arch LinkObjects LinkPlan Relr.Elf

def signed (x modulus : Nat) : Int :=
  if x < modulus/2 then ↑x else ↑x - modulus

def noToc (code : Nat) := code == 116 || code == 124

def control (code : Nat) := code == 10 || code == 11 || noToc code

def bound (code : Nat) := if code == 11 then 65536 else 67108864

/-- AA must be zero. The source instruction supplies LK and all
condition-register and count-register controls. -/
def branch (code inst : Nat) (delta : Int) : ResultOf Nat := do
  let n := bound code
  need (control code && inst/67108864 == (if code == 11 then 16 else 18) && inst%4 ≤ 1)
    "expected relative PowerPC branch"
  need (delta%4 == 0 && decide (-(↑(n/2)) ≤ delta ∧ delta < ↑(n/2)))
    "unaligned or distant PowerPC branch"
  return inst/n*n + (delta % ↑n).toNat + inst%4

def branchDelta (code w : Nat) :=
  signed (w % bound code / 4 * 4) (bound code)

/-- A prefixed Power10 instruction has the prefix at the lower
address, even in a little-endian object. It cannot cross a 64-byte
boundary. The R bit selects PC-relative addressing with RA zero. -/
def prefixed (pc original : Nat) (delta : Int) : ResultOf (Nat × Nat) := do
  let hi := original%2^32
  let lo := original/2^32
  need (pc%4 == 0 && pc%64 != 60 && hi/67108864 == 1 &&
    hi/1048576%2 == 1 && lo/65536%32 == 0 && lo < 2^32)
    "invalid PowerPC prefixed instruction"
  need (decide (-8589934592 ≤ delta ∧ delta < 8589934592)) "PowerPC PCREL34 overflow"
  return (hi/262144*262144 + (delta/65536%262144).toNat,
    lo/65536*65536 + (delta%65536).toNat)

def prefixDelta (a b : Nat) := signed (a%262144*65536 + b%65536) 17179869184

def tocRelative (c : Nat) := (47 ≤ c && c ≤ 50) || c == 63 || c == 64
def relative (c : Nat) := 249 ≤ c && c ≤ 252
def ds (c : Nat) := c == 56 || c == 57 || c == 63 || c == 64

/-- HA includes the carry from the signed low half. DS fields keep the
two low opcode bits and require a word-aligned address. -/
def immediate (code original : Nat) (value : Int) : ResultOf Nat := do
  if [3,47,56,63,249].contains code then
    need (decide (-32768 ≤ value ∧ value < 32768)) "PowerPC signed halfword overflow"
  if ds code then
    need (value%4 == 0) "misaligned PowerPC DS field"
    return (value%65536).toNat + original%4
  let field ← match code with
    | 3 | 4 | 47 | 48 | 249 | 250 => pure value
    | 5 | 49 | 251 => pure (value / 65536)
    | 6 | 50 | 252 => do
      need (decide (-2147483648 ≤ value+32768 ∧ value+32768 < 2147483648))
        "PowerPC adjusted high half overflow"
      pure ((value+32768) / 65536)
    | 39 => pure (value / 2^32)
    | 40 => pure ((value+32768) / 2^32)
    | 41 => pure (value / 2^48)
    | 42 => pure ((value+32768) / 2^48)
    | _ => throw "unsupported PowerPC halfword"
  return (field%65536).toNat

def halves (hi lo : Nat) (isDS : Bool) :=
  signed hi 65536 * 65536 + signed (if isDS then lo/4*4 else lo) 65536

end LinkReference.PPC64
