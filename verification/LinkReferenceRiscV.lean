import LinkReferenceArch

/-! RV64I static CALL/CALL_PLT relaxation. Try all eligible pairs short,
then restore any whose final JAL displacement does not fit. Always derive
new offsets from the original object coordinates. -/
namespace LinkReference.RiscV
open Arch LinkPlan LinkObjects LinkResolve
open Relr.Elf (need)

private def width : Nat → ResultOf Nat
  | 2 | 18 | 19 => pure 8 -- R_RISCV_64, CALL, CALL_PLT
  | 17 => pure 4 -- JAL
  | _ => throw "unsupported RISC-V relocation"

def reachable (delta : Int) := decide (-1048576 ≤ delta ∧ delta < 1048576)

def jal (rd : Nat) (delta : Int) : ResultOf Nat := do
  need (delta % 4 == 0 && reachable delta) "unaligned or distant JAL"
  let imm := (delta % 2097152).toNat
  return 0x6f + rd * 128 + imm / 4096 % 256 * 4096 + imm / 2048 % 2 * 2^20 +
    imm / 2 % 1024 * 2^21 + imm / 1048576 * 2^31

def pair (upper lower : Nat) (delta : Int) : ResultOf (Nat × Nat) := do
  let hi := (delta + 2048) / 4096
  need (decide (-524288 ≤ hi ∧ hi < 524288)) "AUIPC out of range"
  return (upper % 4096 + (hi % 1048576).toNat * 4096,
    lower % 1048576 + (delta % 4096).toNat * 1048576)

private def encode (j : Job) (r : Fixup) : ResultOf (List Site) := do
  if r.code == 2 then
    return [⟨r.owner,r.offset,.abs64,some r.operand.key,r.addend,r.operand.weak⟩]
  let dest := r.destination j
  let pc := r.place j
  need ((lookup j.source.input r.operand.key).isSome && pc % 4 == 0 &&
    dest % 4 == 0 && decide (0 ≤ dest ∧ dest < 2^64)) "invalid RV64I call address"
  let delta := dest - pc
  let put := Arch.word r.owner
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
    !rs.any fun a => a.addend != 0 && (lookup j.source.input a.operand.key).any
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

private def settle (j : Job) (rs cuts : List Fixup) : Nat → ResultOf Job
  | 0 => throw "call relaxation did not converge"
  | fuel+1 => do
    let placed ← resize cuts j
    let move := fun (r : Fixup) => {r with offset := shift cuts r.owner r.offset}
    let keep := cuts.filter fun r =>
      reachable (r.destination placed - (move r).place placed)
    if keep.length != cuts.length then return ← settle j rs keep fuel
    let writes ← rs.mapM fun r =>
      let short := cuts.any fun c => c.owner == r.owner && c.offset == r.offset
      encode placed {(move r) with relax := short}
    return install placed writes.flatten

def backend : Backend where
  machine := 243
  width := width
  relaxHint := fun code hint => (code == 17 || code == 18 || code == 19) && hint == 51
  relocate j rs := do
    let cuts := rs.filter (eligible j rs)
    settle j rs cuts (cuts.length+1)

end LinkReference.RiscV
