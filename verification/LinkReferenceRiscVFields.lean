import LinkReferenceArch

/-! ELF64 RISC-V control-flow and address fields. The paired PC-relative
low names an AUIPC label, which can supply several I- and S-type users. -/
namespace LinkReference.RiscV
open Arch LinkPlan LinkObjects LinkResolve
open Relr.Elf (need)

def reachable (delta : Int) := decide (-1048576 ≤ delta ∧ delta < 1048576)

def jal (rd : Nat) (delta : Int) : ResultOf Nat := do
  need (delta % 2 == 0 && reachable delta) "unaligned or distant JAL"
  let imm := (delta % 2097152).toNat
  return 0x6f + rd * 128 + imm / 4096 % 256 * 4096 + imm / 2048 % 2 * 2^20 +
    imm / 2 % 1024 * 2^21 + imm / 1048576 * 2^31

def branch (inst : Nat) (delta : Int) : ResultOf Nat := do
  let cond := inst / 4096 % 8
  need (inst % 128 == 0x63 && cond != 2 && cond != 3) "expected B-type instruction"
  need (delta % 2 == 0 && decide (-4096 ≤ delta ∧ delta < 4096)) "unaligned or distant BRANCH"
  let imm := (delta % 8192).toNat
  return inst % 128 + imm / 2048 % 2 * 128 + imm / 2 % 16 * 256 +
    inst / 4096 % 8192 * 4096 + imm / 32 % 64 * 2^25 + imm / 4096 * 2^31

def near (delta : Int) := decide (-2048 ≤ delta ∧ delta < 2048)

def cj (delta : Int) : ResultOf Nat := do
  need (delta % 2 == 0 && near delta) "unaligned or distant RVC_JUMP"
  let x := (delta % 4096).toNat
  return 0xa001 + x / 32 % 2 * 4 + x / 2 % 8 * 8 + x / 128 % 2 * 64 +
    x / 64 % 2 * 128 + x / 1024 % 2 * 256 + x / 256 % 4 * 512 +
    x / 16 % 2 * 2048 + x / 2048 * 4096

def cb (inst : Nat) (delta : Int) : ResultOf Nat := do
  need (inst % 4 == 1 && (inst / 8192 == 6 || inst / 8192 == 7)) "expected C.BEQZ/C.BNEZ"
  need (delta % 2 == 0 && decide (-256 ≤ delta ∧ delta < 256)) "unaligned or distant RVC_BRANCH"
  let x := (delta % 512).toNat
  return inst / 8192 * 8192 + inst / 128 % 8 * 128 + 1 + x / 32 % 2 * 4 +
    x / 2 % 4 * 8 + x / 64 % 4 * 32 + x / 8 % 4 * 1024 + x / 256 * 4096

def pair (upper lower : Nat) (delta : Int) : ResultOf (Nat × Nat) := do
  let hi := (delta + 2048) / 4096
  need (decide (-524288 ≤ hi ∧ hi < 524288)) "AUIPC out of range"
  return (upper % 4096 + (hi % 1048576).toNat * 4096,
    lower % 1048576 + (delta % 4096).toNat * 1048576)

/-- Encode both halves of the split S-immediate, preserving the
source, base and store width. -/
def storeLow (inst : Nat) (delta : Int) : Nat :=
  let imm := (delta % 4096).toNat
  inst % 128 + imm % 32 * 128 + inst / 4096 % 8192 * 4096 + imm / 32 * 2^25

def lower (inst : Nat) (store : Bool) (delta : Int) : ResultOf Nat := do
  let op := inst % 128
  let sub := inst / 4096 % 8
  if store then
    need ((op == 0x23 && sub < 4) || (op == 0x27 && 1 ≤ sub && sub ≤ 4)) "expected S-type store"
    return storeLow inst delta
  need ((op == 0x03 && sub < 7) || (op == 0x07 && 1 ≤ sub && sub ≤ 4) ||
    (op == 0x13 && sub != 1 && sub != 5) || ((op == 0x1b || op == 0x67) && sub == 0))
    "expected I-type instruction"
  return inst % 1048576 + (delta % 4096).toNat * 1048576

def canLui (x : Int) :=
  let hi := (x + 2048) / 4096
  decide (-32 ≤ hi ∧ hi < 32 ∧ hi ≠ 0)

def lui16 (rd : Nat) (x : Int) : ResultOf Nat := do
  need (rd != 0 && rd != 2 && canLui x) "invalid C.LUI destination or value"
  let hi := ((x+2048) / 4096 % 64).toNat
  return 0x6001 + rd * 128 + hi % 32 * 4 + hi / 32 * 4096

def fitsLi (x : Int) := decide (-32 ≤ x ∧ x < 32)

/-- A rebased ADDI to x0 can use C.LI with the original destination. -/
def immediate16 (r : Fixup) (x : Int) : ResultOf Nat := do
  let rd := r.original / 128 % 32
  need (r.code == 24 && r.flags % 2 == 1 && r.original &&& 0x707f == 0x13 &&
    rd != 0 && fitsLi x) "invalid C.LI destination or immediate"
  let imm := (x % 64).toNat
  return 0x4001 + rd * 128 + imm % 32 * 4 + imm / 32 * 4096

def highDelta (j : Job) (r : Fixup) (l : Layout := layout j) : ResultOf Int := do
  if r.code == 20 then return (↑(← r.slot j l) : Int) - r.place j l
  return r.destination j l - r.place j l

/-- The low relocation names an anchor in the final symbol table.
A deleted high cannot supply an unrebased low user. -/
def anchor (j : Job) (rs : List Fixup) (r : Fixup) : ResultOf Fixup := do
  need (r.addend == 0) "unexpected PCREL_LO12 addend"
  let some d := r.winner j | throw "missing PCREL_LO12 anchor"
  let some high := rs.find? (fun a => a.owner == d.sectionId && a.offset == d.value &&
    (a.code == 20 || a.code == 23))
    | throw "PCREL_LO12 has no matching upper relocation"
  need (high.width == 4 && high.relativeTo.isNone) "missing live AUIPC"
  return high

def address (j : Job) (rs : List Fixup) (r : Fixup) (l : Layout := layout j) : ResultOf Nat := do
  let inst := r.original
  let dest := r.destination j l
  match r.code with
  | 20 | 23 => -- GOT_HI20 or PCREL_HI20
    need (inst % 128 == 0x17) "expected AUIPC"
    return (← pair inst 0 (← highDelta j r l)).1
  | 24 | 25 => -- PCREL_LO12_I/S
    let high ← anchor j rs r
    lower inst (r.code == 25) (← highDelta j high l)
  | 26 => -- HI20
    need (inst % 128 == 0x37) "expected LUI"
    return (← pair inst 0 (LinkLayout.signed64 dest)).1
  | 27 | 28 => lower inst (r.code == 28) dest -- LO12_I/S
  | 46 =>
    need (inst &&& 0xe003 == 0x6001) "expected C.LUI"
    lui16 (inst / 128 % 32) (LinkLayout.signed64 dest)
  | _ => throw "unknown address relocation"

end LinkReference.RiscV
