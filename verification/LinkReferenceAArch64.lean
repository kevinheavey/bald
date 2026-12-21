import LinkReferenceArch

/-! AArch64 ELF64 RELA. Page calculations use Page(S+A), even when the
addend crosses a page. Branch islands use IP0 and preserve the caller's LR. -/
namespace LinkReference.AArch64
open Arch LinkPlan LinkObjects LinkResolve
open Relr.Elf (need)

private def width : Nat → ResultOf Nat
  | 257 => pure 8 -- ABS64
  | 261 | 275 | 277 | 278 | 282 | 283 | 284 | 285 | 286 => pure 4
  | _ => throw "unsupported AArch64 relocation"

def inRange (delta : Int) : Bool :=
  decide (-134217728 ≤ delta ∧ delta < 134217728)

def branch (opcode : Nat) (delta : Int) : ResultOf Nat := do
  need (delta % 4 == 0 && inRange delta) "unaligned or distant AArch64 branch"
  return opcode * 2^26 + (delta / 4 % 2^26).toNat

def adrp (rd : Nat) (pages : Int) : ResultOf Nat := do
  need (decide (-1048576 ≤ pages ∧ pages < 1048576)) "ADRP out of range"
  let imm := (pages % 2^21).toNat
  return 0x90000000 + imm % 4 * 2^29 + imm / 4 * 32 + rd

def low (inst scale addr : Nat) : ResultOf Nat := do
  need (addr % scale == 0) "unaligned scaled LO12"
  return inst / 2^22 * 2^22 + addr % 4096 / scale * 1024 + inst % 1024

private def instruction (r : Fixup) (pc addr : Nat) : ResultOf Nat := do
  need (pc % 4 == 0) "unaligned instruction"
  let inst := r.original
  match r.code with
  | 282 | 283 => -- JUMP26, CALL26
    let opcode := if r.code == 283 then 37 else 5
    need (inst / 2^26 == opcode) "expected B or BL"
    branch opcode ((addr : Int) - pc)
  | 275 => -- ADR_PREL_PG_HI21
    need (inst &&& 0x9f000000 == 0x90000000) "expected ADRP"
    adrp (inst % 32) ((↑(addr / 4096) : Int) - ↑(pc / 4096))
  | 277 => -- ADD_ABS_LO12_NC
    need (inst &&& 0x7fc00000 == 0x11000000) "expected unshifted ADD"
    low inst 1 addr
  | 278 | 284 | 285 | 286 => -- LDST{8,16,32,64}_ABS_LO12_NC
    let size := if r.code == 278 then 0 else r.code - 283
    need (inst &&& 0x3f000000 == 0x39000000 && inst / 2^30 == size)
      "expected matching unsigned-offset integer load/store"
    low inst (2^size) addr
  | _ => throw "unsupported AArch64 instruction"

/-- Reserve a stub beside its caller only when the displacement overflows.
Growing one section can move another branch out of range. Each retry adds
at least one previously direct site, so the number of sites bounds retries. -/
structure Veneer where
  owner : Nat
  fromOffset : Nat
  offset : Nat

private def stub (vs : List Veneer) (r : Fixup) :=
  vs.find? fun v => v.owner == r.owner && v.fromOffset == r.offset

private def reserve (state : Job × List Veneer) (r : Fixup) : ResultOf (Job × List Veneer) := do
  let (j,vs) := state
  let some p := j.parts.find? (·.block.id == r.owner) | throw "missing caller"
  need (partPermissions p == 5) "veneer requires executable code"
  let some d := lookup j.source.input r.operand.key | throw "missing veneer target"
  need (d.kind == 2 || d.sectionId != r.owner) "cannot clobber IP0 for local branch"
  let off := (p.size + 7) / 8 * 8
  let parts := j.parts.map fun q => if q.block.id == r.owner then {q with size := off+16, alignment := max 8 q.alignment} else q
  return ({j with parts},⟨r.owner,r.offset,off⟩ :: vs)

private def settle (rs : List Fixup) (j : Job) (vs : List Veneer) :
    Nat → ResultOf (Job × List Veneer)
  | 0 => throw "branch placement did not converge"
  | fuel+1 => do
    let distant := rs.filter fun r => (r.code == 282 || r.code == 283) &&
      (stub vs r).isNone && !inRange (r.destination j - r.place j)
    if distant.isEmpty then return (j,vs)
    let (next,more) ← distant.foldlM reserve (j,vs)
    settle rs next more fuel

private def encode (j : Job) (vs : List Veneer) (r : Fixup) : ResultOf (List Site) := do
  let dest := r.destination j
  let pc := r.place j
  let put := Arch.word r.owner
  if r.code == 257 then
    return [⟨r.owner,r.offset,.abs64,some r.operand.key,r.addend,r.operand.weak⟩]
  if r.code == 261 then
    need (decide (-2147483648 ≤ dest - pc ∧ dest - pc < 2147483648)) "PREL32 out of range"
    return [⟨r.owner,r.offset,.pc32,some r.operand.key,r.addend,r.operand.weak⟩]
  need (decide (0 ≤ dest ∧ dest < 2^64)) "address outside ELF64"
  if let some v := stub vs r then
    need (dest % 4 == 0) "unaligned veneer target"
    let addr := (atId (layout j) r.owner).address + v.offset
    return [put r.offset (← instruction r pc addr),
      put v.offset 0x58000050, put (v.offset+4) 0xd61f0200, -- ldr x16, .+8; br x16
      ⟨r.owner,v.offset+8,.abs64,some r.operand.key,r.addend,false⟩]
  return [put r.offset (← instruction r pc dest.toNat)]

def backend : Backend where
  machine := 183
  width := width
  relocate j rs := do
    need (rs.all fun r => (r.code != 282 && r.code != 283) ||
      (lookup j.source.input r.operand.key).isSome) "unsupported unresolved weak branch"
    let (placed,vs) ← settle rs j [] (rs.length+1)
    return install placed (← rs.mapM (encode placed vs)).flatten

end LinkReference.AArch64
