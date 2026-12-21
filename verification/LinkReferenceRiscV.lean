import LinkReferenceRiscVFields
import LinkReferenceRiscVData

/-! RV64 static CALL/CALL_PLT relaxation. Try all eligible pairs short,
then restore any whose final JAL displacement does not fit. Always derive
new offsets from the original object coordinates. -/
namespace LinkReference.RiscV
open Arch LinkPlan LinkObjects LinkResolve
open Relr.Elf (need)

private def width : Nat → ResultOf Nat
  | 2 | 18 | 19 | 36 | 40 => pure 8 -- R_RISCV_64, CALL, CALL_PLT
  | 1 | 16 | 17 | 23 | 24 | 25 | 26 | 27 | 28 | 35 | 39 | 56 | 57 => pure 4
  | 34 | 38 | 44 | 45 | 46 | 55 => pure 2
  | 33 | 37 | 52 | 53 | 54 => pure 1
  | _ => throw "unsupported RISC-V relocation"

def encode (align : Nat) (j : Job) (rs : List Fixup) (r : Fixup) : ResultOf (List Site) := do
  let dest := r.destination j
  let pc := r.place j
  let put := Arch.word r.owner
  let halfword := Arch.half r.owner r.offset
  if r.code == 2 then return [r.field .abs64]
  if r.code == 1 then
    need (decide (-2147483648 ≤ dest ∧ dest < 4294967296)) "R_RISCV_32 out of range"
    return [put r.offset (dest % 4294967296).toNat]
  if r.code == 57 then
    need (decide (-2147483648 ≤ dest-pc ∧ dest-pc < 2147483648)) "R_RISCV_32_PCREL out of range"
    return [r.field .pc32]
  if arithmetic r.code || r.code == 60 || r.code == 61 then return ← data j r
  need (pc % align == 0) "unaligned RISC-V instruction"
  if r.width == 2 then need (r.flags % 2 == 1) "RVC relocation requires compressed code"
  if r.code == 46 then return halfword (← address j rs r)
  if 23 ≤ r.code && r.code ≤ 28 then return [put r.offset (← address j rs r)]
  need ((r.operand.isNone || (r.winner j).isSome) && dest % ↑align == 0 &&
    decide (0 ≤ dest ∧ dest < 2^64)) "invalid RV64 call or branch address"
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
    return [put r.offset (← jal reg delta)]
  let lower := r.original / 2^32
  need (upper % 128 == 0x17 && reg != 0 && lower &&& 0x707f == 0x67 &&
    lower / 32768 % 32 == reg) "expected AUIPC/JALR pair"
  if r.relax then
    return [put r.offset (← jal (lower / 128 % 32) delta)]
  let (a,b) ← pair upper lower delta
  return [put r.offset a,put (r.offset+4) b]

/-- No symbol may point into the removed instruction. Preserve nonzero
addends into a contribution by keeping that contribution unshortened. -/
private def eligible (j : Job) (rs : List Fixup) (r : Fixup) : Bool :=
  let inside := fun x => decide (r.offset < x ∧ x < r.offset+8)
  r.relax && (r.code == 18 || r.code == 19) &&
    j.parts.any (fun p => p.block.id == r.owner && partPermissions p == 5) &&
    !j.source.input.regular.any (fun o => o.defs.any fun d =>
      d.sectionId == r.owner && (inside d.value || inside (d.value+d.size))) &&
    !(rs.flatMap Fixup.terms).any fun a => a.addend != 0 && (a.winner j).any
      (fun d => d.sectionId == r.owner)

def shift (cuts : List Fixup) (owner x : Nat) :=
  x - 4 * (cuts.filter fun r => r.owner == owner && r.offset+8 ≤ x).length

private def resize (cuts : List Fixup) (j : Job) : ResultOf Job := do
  let move := shift cuts
  let size := fun id v n => move id (v+n) - move id v
  let update := fun (o : Object) =>
    {o with defs := o.defs.map fun d =>
      {d with value := move d.sectionId d.value, size := size d.sectionId d.value d.size}}
  let input := {j.source.input with regular := j.source.input.regular.map update}
  let parts := j.parts.map fun p =>
    let id := p.block.id
    let sites := p.block.sites.map fun s => {s with offset := move id s.offset}
    let labels := p.labels.map fun s => {s with value := move id s.value, size := size id s.value s.size}
    {p with size := move id p.size, labels, block.object := update p.block.object, block.sites := sites}
  selectParts j.source.gc j.options .reference input parts j.absolute

private def settle (align : Nat) (j : Job) (rs cuts : List Fixup) : Nat → ResultOf Job
  | 0 => throw "call relaxation did not converge"
  | fuel+1 => do
    let placed ← resize cuts j
    let move := fun (r : Fixup) => {r with offset := shift cuts r.owner r.offset}
    let keep := cuts.filter fun r =>
      reachable (r.destination placed - (move r).place placed)
    if keep.length != cuts.length then return ← settle align j rs keep fuel
    let moved := rs.map fun r =>
      let short := cuts.any fun c => c.owner == r.owner && c.offset == r.offset
      {(move r) with relax := short}
    materialize placed moved (encode align placed moved)

/-- ELF64 permits all four floating-point ABIs. RVE is ELF32 only.
RVC is accumulated across selected objects, while float ABI and TSO
must agree. -/
def validFlags (f : Nat) := f < 8 || (16 ≤ f && f < 24)

def backend (flags : Nat) : Backend where
  machine := 243
  flags := flags
  acceptsFlags f := validFlags f && f / 2 == flags / 2 && (f % 2 == 0 || flags % 2 == 1)
  ialign := if flags % 2 == 1 then 2 else 4
  width := width
  compose := compose
  span code _ b start room := if code == 60 || code == 61 then ulebWidth b start room else width code
  relaxHint := fun code hint => [17,18,19,23,24,25,26,27,28].contains code && hint == 51
  relocate j rs := do
    let cuts := rs.filter (eligible j rs)
    settle (if flags % 2 == 1 then 2 else 4) j rs cuts (cuts.length+1)

/-- Lazy members are decoded before selection. Only extracted files
participate in the output ABI. -/
def decoder : Backend := {backend 0 with acceptsFlags := validFlags}

def choose (objects : List ByteArray) : ResultOf Backend := do
  let flags := objects.map fun b => Relr.Elf.number b 48 4
  let result := backend (flags.foldl (· ||| ·) 0)
  need (flags.all result.acceptsFlags) "incompatible RISC-V ABI flags"
  return result

end LinkReference.RiscV
