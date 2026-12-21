import LinkReferenceArch

/-! Little-endian LoongArch64 ELF instruction fields. The branch
immediates count words. B21 and B26 wrap their high displacement
bits to the bottom of the instruction. -/
namespace LinkReference.LoongArch
open Arch LinkObjects LinkPlan Relr.Elf

def signed (x limit : Nat) : Int :=
  if x < limit/2 then ↑x else ↑x - limit

def scaled (delta : Int) (limit : Nat) : ResultOf Nat := do
  need (delta % 4 == 0 && decide (-(↑limit*2) ≤ delta ∧ delta < ↑limit*2))
    "unaligned or distant LoongArch branch"
  return (delta / 4 % limit).toNat

def branch (code inst : Nat) (delta : Int) : ResultOf Nat := do
  let op := inst / 67108864
  if code == 64 then
    need (22 ≤ op && op ≤ 27) "expected LoongArch two-register branch"
    return op*67108864 + inst%1024 + (← scaled delta 65536)*1024
  if code == 65 then
    need (16 ≤ op && op ≤ 18) "expected LoongArch zero branch"
    let imm ← scaled delta 2097152
    return op*67108864 + inst/32%32*32 + imm%65536*1024 + imm/65536
  need (code == 66 && (op == 20 || op == 21)) "expected LoongArch B or BL"
  let imm ← scaled delta 67108864
  return op*67108864 + imm%65536*1024 + imm/65536

def branchDelta (code w : Nat) :=
  let low := w/1024%65536
  if code == 64 then 4 * signed low 65536
  else if code == 65 then 4 * signed (w%32*65536 + low) 2097152
  else 4 * signed (w%1024*65536 + low) 67108864

def upper (op reg : Nat) (value : Int) :=
  op * 33554432 + (value % 1048576).toNat*32 + reg

def highValue (w : Nat) := signed (w/32%1048576) 1048576

def callPair (code original : Nat) (delta : Int) : ResultOf (Nat × Nat) := do
  let hi := original%2^32
  let lo := original/2^32
  let op := if code == 110 then 15 else 14
  let tmp := hi%32
  need ((code == 110 || code == 127) && hi/33554432 == op && tmp != 0 &&
    lo/67108864 == 19 && lo/32%32 == tmp) "expected LoongArch PCADDU and matched JIRL"
  let high := if code == 110 then (delta + 131072) / 262144 else delta / 4096
  let low := delta / 4 % (if code == 110 then 65536 else 1024)
  need (delta % 4 == 0 && decide (-524288 ≤ high ∧ high < 524288))
    "unaligned or distant LoongArch call pair"
  return (upper op tmp high, 0x4c000000 + low.toNat*1024 + lo%1024)

def callDelta (code a b : Nat) :=
  highValue a * (if code == 110 then 262144 else 4096) + 4 * signed (b/1024%65536) 65536

def pcaddi (rd : Nat) (delta : Int) : ResultOf Nat := do
  let imm ← scaled delta 1048576
  return upper 12 rd imm

/-- PCALAU12I uses the page of P, with a signed low twelve-bit
operand at the consumer. Round S+A before subtracting the page. -/
def page (inst pc : Nat) (dest : Int) : ResultOf Nat := do
  let n := (dest + 2048) / 4096 - ↑(pc / 4096)
  need (inst / 33554432 == 13 && inst%32 != 0) "expected LoongArch PCALAU12I"
  need (decide (-524288 ≤ n ∧ n < 524288)) "LoongArch page out of range"
  return upper 13 (inst%32) n

def low12 (inst : Nat) (dest : Int) : ResultOf Nat := do
  let op := inst/4194304
  need (op == 10 || op == 11 || op == 14 || (160 ≤ op && op ≤ 179))
    "expected LoongArch immediate, load or store"
  return op*4194304 + (dest%4096).toNat*1024 + inst%1024

def pageAddress (pc hi lo : Nat) :=
  (↑(pc/4096) + highValue hi)*4096 + signed (lo/1024%4096) 4096

def absolute (code inst : Nat) (dest : Int) : ResultOf Nat := do
  if code == 68 then return ← low12 inst dest
  if code == 70 then
    need (inst / 4194304 == 12) "expected LoongArch LU52I.D"
    return 0x03000000 + (dest/2^52%4096).toNat*1024 + inst%1024
  let op := if code == 67 then 10 else 11
  need ((code == 67 || code == 69) && inst / 33554432 == op) "expected LoongArch LU12I.W or LU32I.D"
  return upper op (inst%32) (dest / (if code == 67 then 4096 else 4294967296))

end LinkReference.LoongArch
