import LinkReferenceRiscVMetadata
import LinkReferenceRiscVFar
import LinkReferenceRiscVReturn
import LinkReferenceRiscVIsa
import LinkReferenceRiscVOptimize
import LinkReferenceRiscVGot
import LinkReferenceRiscVData

/-! RV64 ELF64 relocation and relaxation. Check each proposed layout
with its reflowed alignment, remapped addresses and final encodings. -/
namespace LinkReference.RiscV
open Arch LinkPlan LinkObjects LinkResolve
open Relr.Elf (need)

private def width : Nat → ResultOf Nat
  | 2 | 18 | 19 | 36 | 40 => pure 8 -- R_RISCV_64, CALL, CALL_PLT
  | 1 | 16 | 17 | 20 | 23 | 24 | 25 | 26 | 27 | 28 | 35 | 39 | 41 | 56 | 57 | 59 => pure 4
  | 34 | 38 | 44 | 45 | 46 | 55 => pure 2
  | 33 | 37 | 52 | 53 | 54 => pure 1
  | _ => throw "unsupported RISC-V relocation"

def targetOK (align : Nat) (j : Job) (r : Fixup) (l : Layout := layout j) : Bool :=
  let dest := branchTarget j r l
  (r.operand.isNone || (r.winner j).isSome || unresolvedWeak j r) && dest % ↑align == 0 &&
    decide (0 ≤ dest ∧ dest < 2^64)

def call (align : Nat) (j : Job) (r : Fixup) (l : Layout := layout j) : ResultOf (List Site) := do
  need (r.place j l % align == 0 && targetOK align j r l &&
    (r.width != 2 || r.flags % 2 == 1)) "invalid RV64 call address"
  let delta := branchTarget j r l - r.place j l
  let put := Arch.word r.owner
  let halfword := Arch.half r.owner r.offset
  let upper := r.original % 2^32
  let reg := upper / 128 % 32
  let lower := r.original / 2^32
  need (upper % 128 == 0x17 && reg != 0 && lower &&& 0x707f == 0x67 &&
    lower / 32768 % 32 == reg) "expected AUIPC/JALR pair"
  if r.width == 2 then
    need (lower / 128 % 32 == 0) "C.J cannot write a return address"
    return halfword (← cj delta)
  if r.width == 4 then return [put r.offset (← jal (lower / 128 % 32) delta)]
  need (r.width == 8) "invalid RISC-V call width"
  let (a,b) ← pair upper lower delta
  return [put r.offset a,put (r.offset+4) b]

/-- Branch, JAL and their compressed forms all preserve the target
and any tested registers. A narrowed JAL must discard the link. -/
def control (align : Nat) (j : Job) (r : Fixup) (l : Layout := layout j) : ResultOf (List Site) := do
  let pc := r.place j l
  let dest := branchTarget j r l
  let put := Arch.word r.owner
  let halfword := Arch.half r.owner r.offset
  need (pc % align == 0) "unaligned RISC-V instruction"
  need (r.width != 2 || r.flags % 2 == 1) "RVC relocation requires compressed code"
  need (targetOK align j r l) "invalid RV64 branch address"
  let delta := dest - pc
  if r.code == 16 then return [put r.offset (← branch r.original delta)]
  if r.code == 44 then return halfword (← cb r.original delta)
  if r.code == 45 then
    need (r.original &&& 0xe003 == 0xa001) "expected C.J"
    return halfword (← cj delta)
  let upper := r.original % 2^32
  let reg := upper / 128 % 32
  if r.code == 17 then
    need (upper % 128 == 0x6f) "expected JAL"
    if r.width == 2 then
      need (reg == 0) "C.J cannot write a return address"
      return halfword (← cj delta)
    return [put r.offset (← jal reg delta)]
  throw "unsupported RISC-V instruction"

def localTransfer (r : Fixup) (l : Layout) : Fixup :=
  {r with
    code := r.code-localBase, operand := none,
    addend := (↑(atId l (r.islandOwner.getD r.owner)).address : Int) + r.addend}

def encode (align : Nat) (j : Job) (rs : List Fixup) (r : Fixup) (l : Layout := layout j) : ResultOf (List Site) := do
  if r.code == 18 || r.code == 19 then return ← call align j r l
  if r.code == 16 || r.code == 17 || r.code == 44 || r.code == 45 then
    return ← control align j r l
  let dest := r.destination j l
  let pc := r.place j l
  let put := Arch.word r.owner
  let halfword := Arch.half r.owner r.offset
  if r.code == 43 then return ← nops r pc
  if r.code == 2 then return [r.field .abs64]
  if r.code == 1 then
    need (decide (-2147483648 ≤ dest ∧ dest < 4294967296)) "R_RISCV_32 out of range"
    return [put r.offset (dest % 4294967296).toNat]
  if r.code == 57 then return ← r.relative32 j l
  if r.code == 59 then
    -- A missing weak PLT target contributes no displacement, even
    -- when the table itself is more than 2 GiB from address zero.
    let row := if unresolvedWeak j r then r.withBase pc else r
    return ← row.relative32 j l
  if r.code == 41 then return ← r.slotRelative j l
  if arithmetic r.code || r.code == 60 || r.code == 61 then return ← data j r l
  need (pc % align == 0) "unaligned RISC-V instruction"
  if (r.code == 23 || r.code == 26) && r.width == 0 then return []
  if let some (t,gp) := r.relativeTo then
    if r.width == 2 then return halfword (← immediate16 r (LinkLayout.signed64 (t.destination j l)))
    return [put r.offset (← relative j l r t gp)]
  if r.width == 2 then need (r.flags % 2 == 1) "RVC relocation requires compressed code"
  if r.code == 26 && r.width == 2 then
    need (r.original % 128 == 0x37) "expected LUI"
    return halfword (← lui16 (r.original / 128 % 32) (LinkLayout.signed64 dest))
  if r.code == 46 then return halfword (← address j rs r l)
  if r.code == 20 || (23 ≤ r.code && r.code ≤ 28) then return [put r.offset (← address j rs r l)]
  if r.code == Far.code then return ← Far.emit align j r l
  if r.code ≥ localBase then
    let row := localTransfer r l
    if row.code == 18 || row.code == 19 then return ← call align j row l
    return ← control align j row l
  throw "unsupported RISC-V instruction"

/-- Check one complete assignment without changing any requested width.
Invalid choices leave the search free to revisit every other site. -/
def solve (align : Nat) (j : Job) (rs : List Fixup) (choices : List Edit) : ResultOf Solution := do
  let edits ← padding j rs choices
  need (Implicit.stable (Implicit.bounds j rs) edits) "RISC-V implicit transfer moved"
  let placed ← resize edits j
  let next := choices.filterMap (widen j placed edits)
  need (saving next == saving choices) "invalid RISC-V shortening"
  let moved := rs.map (moveFixup j edits)
  let out ← materialize placed moved (fun r => encode align placed moved r)
  need (target (layout out) out.start % align == 0) "unaligned entry point"
  need (decide (Supported out)) "invalid executable entry or load limit"
  Returns.feasible align j rs out
  need (footprint out + saving edits == footprint j) "inconsistent relaxation size"
  need (checkLocations j rs placed edits) "inconsistent RISC-V placement bounds"
  return ⟨choices,edits,out⟩

def settle (align : Nat) (j : Job) (rs : List Fixup) (choices : List Edit) : ResultOf Job := do
  return (← optimizeFrom (solve align j rs) rs choices (windows j rs)).output

/-- ELF64 permits all four floating-point ABIs. RVE is ELF32 only.
RVC is accumulated across selected objects, while float ABI and TSO
must agree. -/
def validFlags (f : Nat) := f < 8 || (16 ≤ f && f < 24)

def backend (flags : Nat) (relax : Bool) (gp : Bool := false) : Backend where
  machine := 243
  siteFlags := Isa.flags
  mayRelax := relax
  mayUseGP := gp
  got := fun c => c == 20 || c == 41
  gotAddend := (· == 41)
  flags := flags
  acceptsFlags f := validFlags f && f / 2 == flags / 2 && (f % 2 == 0 || flags % 2 == 1)
  ialign := if flags % 2 == 1 then 2 else 4
  width := width
  compose := compose
  span code _ a b start room :=
    if code == 43 then alignmentWidth a b start room
    else if code == 60 || code == 61 then ulebWidth b start room
    else width code
  original code b start n := if code == 43 then 0 else Relr.Elf.number b start n
  relaxHint := fun code hint => [17,18,19,20,23,24,25,26,27,28].contains code && hint == 51
  relocate j rs := do
    let choices := if relax then candidates j rs gp else []
    settle (if flags % 2 == 1 then 2 else 4) j rs choices

/-- Lazy members are decoded before selection. Only extracted files
participate in the output ABI. -/
def decoder : Backend := {backend 0 true with acceptsFlags := validFlags}

def choose (objects : List ByteArray) (relax : Bool) (gp : Bool := false) : ResultOf Backend := do
  let flags := objects.map fun b => Relr.Elf.number b 48 4
  let files ← objects.mapM Attributes.read
  Attributes.validate files
  let result := backend (flags.foldl (· ||| ·) 0) relax (gp && Attributes.allowsGP files)
  need (flags.all result.acceptsFlags) "incompatible RISC-V ABI flags"
  let data ← Attributes.output files
  return GotRelax.wrap {result with attributes := data}

end LinkReference.RiscV
