import LinkReferenceAArch64Islands
import LinkReferenceAArch64Patch

/-! AArch64 ELF64 RELA. Page calculations use Page(S+A), even when the
addend crosses a page. Long B and BL veneers use IP0 and preserve LR. -/
namespace LinkReference.AArch64
open Arch LinkPlan LinkObjects LinkResolve
open Relr.Elf (need)

private def width : Nat → ResultOf Nat
  | 257 | 260 | 307 => pure 8 -- ABS64, PREL64, GOTREL64
  | 259 | 262 => pure 2 -- ABS16, PREL16
  | 258 | 261 | 308 | 309 | 310 | 311 | 312 | 313 | 314 | 315 | 316 => pure 4
  | code => if (263 ≤ code && code ≤ 280) || (282 ≤ code && code ≤ 293) ||
      (299 ≤ code && code ≤ 306) then pure 4
    else throw "unsupported AArch64 relocation"

def adrp (rd : Nat) (pages : Int) : ResultOf Nat := do
  need (decide (-1048576 ≤ pages ∧ pages < 1048576)) "ADRP out of range"
  let imm := (pages % 2^21).toNat
  return 0x90000000 + imm % 4 * 2^29 + imm / 4 * 32 + rd

def adr (rd : Nat) (delta : Int) : ResultOf Nat := do
  need (decide (-1048576 ≤ delta ∧ delta < 1048576)) "ADR out of range"
  let imm := (delta % 2^21).toNat
  return 0x10000000 + imm % 4 * 2^29 + imm / 4 * 32 + rd

def low (inst scale addr : Nat) : ResultOf Nat := do
  need (addr % scale == 0) "unaligned scaled LO12"
  return inst / 2^22 * 2^22 + addr % 4096 / scale * 1024 + inst % 1024

def instruction (r : Fixup) (pc addr : Nat) : ResultOf Nat := do
  need (pc % 4 == 0) "unaligned instruction"
  let inst := r.original
  match r.code with
  | 273 | 279 | 280 => small r.code inst ((addr : Int) - pc)
  | 274 => -- ADR_PREL_LO21
    need (inst &&& 0x9f000000 == 0x10000000) "expected ADR"
    adr (inst % 32) ((addr : Int) - pc)
  | 275 | 276 => -- ADR_PREL_PG_HI21 and its unchecked variant
    need (inst &&& 0x9f000000 == 0x90000000) "expected ADRP"
    let pages := (↑(addr / 4096) : Int) - ↑(pc / 4096)
    let encoded := if r.code == 275 then pages else (pages + 1048576) % 2097152 - 1048576
    adrp (inst % 32) encoded
  | 277 => -- ADD_ABS_LO12_NC
    need (inst &&& 0x7fc00000 == 0x11000000) "expected unshifted ADD"
    low inst 1 addr
  | 278 | 284 | 285 | 286 | 299 => -- LDST{8,16,32,64,128}_ABS_LO12_NC
    let size := if r.code == 278 then 0 else if r.code == 299 then 4 else r.code - 283
    need (transfer inst size) "expected matching unsigned-offset load/store"
    low inst (2^size) addr
  | _ => throw "unsupported AArch64 instruction"

def opcode (r : Fixup) : Nat := if r.code == 283 then 37 else 5

def fallthrough (r : Fixup) (j : Job) :=
  r.code == 283 && r.operand.any Ref.weak && (r.winner j).isNone

def transferPlan (j : Job) (v : Option Veneer) (r : Fixup) (l : Layout := layout j) : ResultOf (List Site) := do
  let dest := r.destination j l
  let pc := r.place j l
  need (pc % 4 == 0 && r.original / 2^26 == opcode r) "unaligned instruction or expected B or BL"
  if fallthrough r j then
    return [Arch.word r.owner r.offset (← branch (opcode r) 4)]
  need (decide (0 ≤ dest ∧ dest < 2^64)) "address outside ELF64"
  if let some stub := v then
    need (dest % 4 == 0) "unaligned veneer target"
    need (!r.relax || stub.guarded) "unguarded return into a veneer"
    let addr := (atId l r.owner).address + stub.offset
    let w ← branch (opcode r) ((addr : Int) - pc)
    return Arch.word r.owner r.offset w :: veneerWords r stub.offset ++ stub.guards r.owner
  return [Arch.word r.owner r.offset (← branch (opcode r) (dest - pc))]

def usesGot (code : Nat) :=
  (300 ≤ code && code ≤ 306) || [309,310,311,312,313,315].contains code

def usesBase (code : Nat) := code == 307 || code == 308

/-- Table-relative data use the symbol itself, without a pointer slot.
The signed word must fit. The doubleword takes the low 64 bits. -/
def gotRelative (j : Job) (r : Fixup) (l : Layout) : ResultOf (List Site) := do
  let delta := r.destination j l - (atId l (Got.owner j)).address
  if r.code == 307 then return [⟨r.owner,r.offset,.abs64,none,delta,false⟩]
  need (decide (-2147483648 ≤ delta ∧ delta < 2147483648)) "GOTREL32 out of range"
  return [word r.owner r.offset (delta % 4294967296).toNat]

def gotLoad (inst addr base : Nat) : ResultOf Nat := do
  need (base ≤ addr && addr < base + 32768 && (addr-base) % 8 == 0)
    "GOT load offset out of range"
  return inst / 2^22 * 2^22 + (addr - base) / 8 * 1024 + inst % 1024

def gotInstruction (j : Job) (r : Fixup) (l : Layout := layout j) : ResultOf Nat := do
  let pc := r.place j l
  let addr ← r.slot j l
  need (pc % 4 == 0) "unaligned GOT instruction"
  let inst := r.original
  let table := (atId l (Got.owner j)).address
  match r.code with
  | 300 | 301 | 302 | 303 | 304 | 305 | 306 =>
    -- The group and overflow rules match signed MOVW_PREL, with
    -- the GOT base in place of P and the slot in place of S+A.
    let op := inst / 2^29 % 4
    need (if r.code % 2 == 1 then op == 3 else op == 0 || op == 2)
      "expected MOVK or checked MOVN/MOVZ for GOT offset"
    movWide (r.code-13) inst addr table
  | 309 => -- GOT_LD_PREL19
    need (inst / 2^24 == 0x58) "expected literal GOT load"
    scaled inst 19 ((addr : Int) - pc)
  | 311 => -- ADR_GOT_PAGE
    need (inst &&& 0x9f000000 == 0x90000000) "expected ADRP to GOT"
    adrp (inst % 32) ((↑(addr/4096) : Int) - ↑(pc/4096))
  | 310 | 312 | 313 => -- LD64_GOTOFF_LO15, GOT_LO12_NC and GOTPAGE_LO15
    need (inst &&& 0xffc00000 == 0xf9400000) "expected 64-bit GOT load"
    if r.code == 312 then return ← low inst 8 addr
    gotLoad inst addr (if r.code == 310 then table else table / 4096 * 4096)
  | _ => throw "unsupported AArch64 GOT relocation"

def encode (j : Job) (vs : List Veneer) (r : Fixup) (l : Layout := layout j) : ResultOf (List Site) := do
  if r.code == 282 || r.code == 283 then return ← transferPlan j (stub vs r) r l
  if r.code == 279 || r.code == 280 then return ← conditionalPlan j (stub vs r) r l
  let dest := r.destination j l
  let pc := r.place j l
  let put := Arch.word r.owner
  if r.code == 316 then return ← Patch.emit pc r
  if r.code == 307 || r.code == 308 then return ← gotRelative j r l
  if r.code == 315 then return ← r.slotRelative j l
  if usesGot r.code then return [put r.offset (← gotInstruction j r l)]
  if r.code ≤ 262 || r.code == 314 then return ← data j r l
  if (263 ≤ r.code && r.code ≤ 272) || (287 ≤ r.code && r.code ≤ 293) then
    need (pc % 4 == 0) "unaligned instruction"
    return [put r.offset (← movWide r.code r.original dest pc)]
  need (decide (0 ≤ dest ∧ dest < 2^64)) "address outside ELF64"
  return [put r.offset (← instruction r pc dest.toNat)]

def checkBranches (j : Job) (rs : List Fixup) : ResultOf Unit :=
  need (rs.all fun r => ![279,280,282].contains r.code ||
    !r.operand.any Ref.weak || (r.winner j).isSome) "unsupported unresolved weak branch"

def backend : Backend where
  machine := 183
  marker := fun c => c == 0 || c == 256
  patch := (· == 316)
  selectRows j rs trial := Returns.protect j <$> Patch.select j rs trial
  got := usesGot
  gotBase := usesBase
  gotAddend := (· == 315)
  width := width
  relocate j rs := do
    -- AAELF64 specifies the next instruction for an unresolved weak
    -- CALL26. There is no corresponding fallthrough rule for a jump.
    checkBranches j rs
    let (placed,vs) ← extend rs j rs
    materialize placed rs (fun r => encode placed vs r) (!vs.isEmpty)

end LinkReference.AArch64
