import LinkReferenceAArch64Extra

/-! AArch64 ELF64 RELA. Page calculations use Page(S+A), even when the
addend crosses a page. Branch islands use IP0 and preserve the caller's LR. -/
namespace LinkReference.AArch64
open Arch LinkPlan LinkObjects LinkResolve
open Relr.Elf (need)

private def width : Nat → ResultOf Nat
  | 257 | 260 => pure 8 -- ABS64, PREL64
  | 259 | 262 => pure 2 -- ABS16, PREL16
  | 258 | 261 | 299 | 309 | 311 | 312 | 313 | 314 => pure 4
  | code => if (263 ≤ code && code ≤ 280) || (282 ≤ code && code ≤ 293) then pure 4
    else throw "unsupported AArch64 relocation"

def inRange (delta : Int) : Bool :=
  decide (-134217728 ≤ delta ∧ delta < 134217728)

def branch (opcode : Nat) (delta : Int) : ResultOf Nat := do
  need (delta % 4 == 0 && inRange delta) "unaligned or distant AArch64 branch"
  return opcode * 2^26 + (delta / 4 % 2^26).toNat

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

/-- One entry per branch that needs a stub. B and BL sites in the same
contribution can share a body for the same symbol and addend. -/
structure Veneer where
  owner : Nat
  fromOffset : Nat
  offset : Nat
  key : Option Nat
  addend : Int

def stub (vs : List Veneer) (r : Fixup) :=
  vs.find? fun v => v.owner == r.owner && v.fromOffset == r.offset

def body (vs : List Veneer) (r : Fixup) :=
  vs.find? fun v => v.owner == r.owner && v.key == r.key && v.addend == r.addend

def allocate (j : Job) (vs : List Veneer) (r : Fixup) : ResultOf (Job × Nat) := do
  let some p := j.parts.find? (·.block.id == r.owner) | throw "missing caller"
  need (partPermissions p == 5) "veneer requires executable code"
  need ((r.winner j).all fun d => d.kind == 2 || d.sectionId != r.owner)
    "cannot clobber IP0 for local branch"
  if let some v := body vs r then
    return (j,v.offset)
  let off := (p.size + 7) / 8 * 8
  let parts := j.parts.map fun q => if q.block.id == r.owner then
    {q with size := off+16, alignment := max 8 q.alignment} else q
  return ({j with parts},off)

def reserve (state : Job × List Veneer) (r : Fixup) : ResultOf (Job × List Veneer) := do
  let (j,vs) := state
  let (next,off) ← allocate j vs r
  return (next,⟨r.owner,r.offset,off,r.key,r.addend⟩ :: vs)

def distant (j : Job) (r : Fixup) :=
  (r.code == 282 || r.code == 283) && !(r.operand.any Ref.weak && (r.winner j).isNone) &&
    !inRange (r.destination j - r.place j)

/-- Once a branch gets a veneer, remove the site from the worklist.
Recheck all remaining sites at the new placement after each batch. -/
def settle (rs : List Fixup) (j : Job) (vs : List Veneer) : ResultOf (Job × List Veneer) := do
  let work := rs.partition (distant j)
  if _done : work.1.isEmpty then return (j,vs)
  let (next,more) ← work.1.foldlM reserve (j,vs)
  settle work.2 next more
termination_by rs.length
decreasing_by
  simp only [work,List.partition_eq_filter_filter] at _done ⊢
  obtain ⟨r,h⟩ := List.exists_mem_of_ne_nil _ (mt List.isEmpty_iff.mpr _done)
  obtain ⟨member,far⟩ := List.mem_filter.mp h
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r,member,by simp [far]⟩

def opcode (r : Fixup) : Nat := if r.code == 283 then 37 else 5

def fallthrough (r : Fixup) (j : Job) :=
  r.code == 283 && r.operand.any Ref.weak && (r.winner j).isNone

def veneerWords (r : Fixup) (off : Nat) : List Site :=
  [Arch.word r.owner off 0x58000050, Arch.word r.owner (off+4) 0xd61f0200,
   ⟨r.owner,off+8,.abs64,r.key,r.addend,false⟩]

def transferPlan (j : Job) (v : Option Veneer) (r : Fixup) (l : Layout := layout j) : ResultOf (List Site) := do
  let dest := r.destination j l
  let pc := r.place j l
  need (pc % 4 == 0 && r.original / 2^26 == opcode r) "unaligned instruction or expected B or BL"
  if fallthrough r j then
    return [Arch.word r.owner r.offset (← branch (opcode r) 4)]
  need (decide (0 ≤ dest ∧ dest < 2^64)) "address outside ELF64"
  if let some stub := v then
    need (dest % 4 == 0) "unaligned veneer target"
    let addr := (atId l r.owner).address + stub.offset
    let w ← branch (opcode r) ((addr : Int) - pc)
    return Arch.word r.owner r.offset w :: veneerWords r stub.offset
  return [Arch.word r.owner r.offset (← branch (opcode r) (dest - pc))]

def usesGot (code : Nat) := [309,311,312,313].contains code

def gotInstruction (j : Job) (r : Fixup) (l : Layout := layout j) : ResultOf Nat := do
  let pc := r.place j l
  let addr ← r.slot j l
  need (pc % 4 == 0) "unaligned GOT instruction"
  let inst := r.original
  match r.code with
  | 309 => -- GOT_LD_PREL19
    need (inst / 2^24 == 0x58) "expected literal GOT load"
    scaled inst 19 ((addr : Int) - pc)
  | 311 => -- ADR_GOT_PAGE
    need (inst &&& 0x9f000000 == 0x90000000) "expected ADRP to GOT"
    adrp (inst % 32) ((↑(addr/4096) : Int) - ↑(pc/4096))
  | 312 | 313 => -- LD64_GOT_LO12_NC and LD64_GOTPAGE_LO15
    need (inst &&& 0xffc00000 == 0xf9400000) "expected 64-bit GOT load"
    if r.code == 312 then return ← low inst 8 addr
    let base := (atId l (Got.owner j)).address / 4096 * 4096
    need (base ≤ addr && addr < base + 32768 && addr % 8 == 0) "GOTPAGE_LO15 out of range"
    return inst / 2^22 * 2^22 + (addr - base) / 8 * 1024 + inst % 1024
  | _ => throw "unsupported AArch64 GOT relocation"

def encode (j : Job) (vs : List Veneer) (r : Fixup) (l : Layout := layout j) : ResultOf (List Site) := do
  if r.code == 282 || r.code == 283 then return ← transferPlan j (stub vs r) r l
  let dest := r.destination j l
  let pc := r.place j l
  let put := Arch.word r.owner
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
  got := usesGot
  width := width
  relocate j rs := do
    -- AAELF64 specifies the next instruction for an unresolved weak
    -- CALL26. There is no corresponding fallthrough rule for a jump.
    checkBranches j rs
    let (placed,vs) ← settle rs j []
    materialize placed rs (fun r => encode placed vs r) (!vs.isEmpty)

end LinkReference.AArch64
