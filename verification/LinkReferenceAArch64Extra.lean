import LinkReferenceArch

/-! AArch64 ELF64 data, immediate and small PC-relative fields. -/
namespace LinkReference.AArch64
open Arch LinkPlan LinkObjects LinkResolve
open Relr.Elf (need)

/-- A halfword and the ABS32 field accept either a zero-extended
or a sign-extended input. A PREL displacement must fit signed. -/
def data (j : Job) (r : Fixup) (l : Layout) : ResultOf (List Site) := do
  let dest := r.destination j l
  let pc := r.place j l
  let delta := dest - pc
  match r.code with
  | 257 => return [r.field .abs64]
  | 258 =>
    need (decide (-2147483648 ≤ dest ∧ dest < 4294967296)) "ABS32 out of range"
    return [word r.owner r.offset (dest % 4294967296).toNat]
  | 259 =>
    need (decide (-32768 ≤ dest ∧ dest < 65536)) "ABS16 out of range"
    return half r.owner r.offset (dest % 65536).toNat
  | 260 => return [r.field .pc64]
  | 261 => r.relative32 j l
  | 314 => -- AAELF64 uses P for an unresolved weak PLT32 reference.
    if r.operand.any Ref.weak && (r.winner j).isNone then
      return ← (r.withBase pc).relative32 j l
    r.relative32 j l
  | 262 =>
    need (decide (-32768 ≤ delta ∧ delta < 32768)) "PREL16 out of range"
    return half r.owner r.offset (delta % 65536).toNat
  | _ => throw "unsupported AArch64 data relocation"

/-- TBZ/TBNZ use imm14. The other small branches and literal loads
use imm19. In both cases the immediate starts at bit five. -/
def scaled (inst width : Nat) (delta : Int) : ResultOf Nat := do
  let span : Int := 2^(width+1)
  need (delta % 4 == 0 && decide (-span ≤ delta ∧ delta < span))
    "unaligned or distant AArch64 imm14/imm19"
  return inst / (32 * 2^width) * (32 * 2^width) +
    (delta / 4 % 2^width).toNat * 32 + inst % 32

def small (code inst : Nat) (delta : Int) : ResultOf Nat := do
  match code with
  | 273 => -- LD_PREL_LO19
    need (inst &&& 0x3b000000 == 0x18000000 && inst &&& 0xc4000000 != 0xc4000000)
      "expected literal load or prefetch"
  | 279 => -- TSTBR14
    need (inst &&& 0x7e000000 == 0x36000000) "expected TBZ/TBNZ"
  | 280 => -- CONDBR19
    need (inst &&& 0xff000000 == 0x54000000 || inst &&& 0x7e000000 == 0x34000000)
      "expected conditional branch"
  | _ => throw "unsupported AArch64 short instruction"
  scaled inst (if code == 279 then 14 else 19) delta

def movGroup (code : Nat) :=
  if code < 270 then (code-263)/2 else if code < 273 then code-270 else (code-287)/2

/-- The checked signed forms select MOVN for negative values and MOVZ
otherwise. A lower, unchecked group preserves the original MOVK. -/
def movWide (code inst : Nat) (dest : Int) (pc : Nat) : ResultOf Nat := do
  let group := movGroup code
  let opc := inst / 2^29 % 4
  let signed := decide (270 ≤ code)
  let checked := if code < 270 then code % 2 == 1 else code < 287 || code % 2 == 1
  let x := if code < 287 then dest else dest - pc
  need (inst &&& 0x1f800000 == 0x12800000 && opc != 1 && inst / 2^21 % 4 == group &&
    (group < 2 || inst / 2^31 == 1)) "expected matching MOV wide instruction"
  let limit : Int := 2^(16*(group+1))
  if checked && group != 3 then
    need (decide ((if signed then -limit else 0) ≤ x ∧ x < limit)) "MOV wide out of range"
  let adjust := checked && signed
  let neg := adjust && decide (x < 0)
  let value := if neg then -x-1 else x
  let op := if adjust then (if neg then 0 else 2) else opc
  let hi := inst / 2^31 * 4 + op
  return hi * 2^29 + inst / 2^21 % 256 * 2^21 +
    (value / 2^(16*group) % 65536).toNat * 32 + inst % 32

/-- Match the encoded transfer size. SIMD/FP uses size zero with
opc[1] set for a 128-bit transfer. PRFM scales its offset by eight. -/
def transfer (inst size : Nat) : Bool :=
  let sz := inst / 2^30
  let v := inst / 2^26 % 2
  let opc := inst / 2^22 % 4
  inst &&& 0x3b000000 == 0x39000000 &&
    (if v == 1 && opc ≥ 2 then sz == 0 && size == 4
     else sz == size && !(sz ≥ 2 && opc == 3))

end LinkReference.AArch64
