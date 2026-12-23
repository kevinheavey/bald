import SystemLinkLower
import SystemLinkThunk

/-! Code changes on each machine, before the scan. An executable knows the
offset of its own thread-local variables from the thread pointer. The four
instructions of a TLS descriptor compute it directly, since a static program
has nothing to process the descriptor, and older loaders for LoongArch cannot.
For a variable of a library, these read a GOT entry on LoongArch. The ABIs fix the
register of the result and allow these instructions to change one at a time.

A PowerPC function in another module has its own TOC pointer. The entry for
the call saves ours, and the instruction after the call restores it. -/
namespace SystemLink.Edit
open Relr.Elf
open Lower (Change)

/-- What the changes need to know about a symbol of the object. -/
structure Target where
  name : String
  /-- The definition moves together with the code. -/
  near : Bool
  /-- A call can come back with another TOC pointer. -/
  leaves : Bool

/-- Replace a whole instruction and maybe its relocation. -/
private def swap (r : Reloc) (word : Nat) (code : Option Nat) : Change :=
  ⟨r.offset,(List.range 4).map fun i => word/256^i%256,(code.map fun n => {r with code := n, base := none}).toList⟩

/-- For each relocation of a descriptor, the bits of the instruction to
compare, their value, and the new instruction and relocation. -/
def descriptorForm : Machine → Nat → Option (Nat × Nat × Nat × Option Nat)
  | .aarch64, 562 => some (0x9f00001f,0x90000000,0xd2a00000,some 545)     -- adrp x0 to movz
  | .aarch64, 563 => some (0xffc003e0,0xf9400000,0xf2800000,some 548)     -- ldr from x0 to movk
  | .aarch64, 564 => some (0xffc003ff,0x91000000,0xd503201f,none)         -- add x0, x0
  | .aarch64, 569 => some (0xfffffc1f,0xd63f0000,0xd503201f,none)         -- blr
  | .riscv, 62 => some (0x0000007f,0x00000017,0x00000013,none)            -- auipc
  | .riscv, 0x3e003f => some (0x0000707f,0x00003003,0x00000013,none)      -- ld
  | .riscv, 0x3e0040 => some (0x00007fff,0x00000513,0x00000537,some 29)   -- addi a0 to lui
  | .riscv, 0x3e0041 => some (0x0000707f,0x00000067,0x00050513,some 30)   -- jalr to addi
  | .loongarch, 111 => some (0xfe00001f,0x1a000004,0x14000004,some 83)    -- pcalau12i a0 to lu12i.w
  | .loongarch, 112 => some (0xffc003ff,0x02c00084,0x03800084,some 84)    -- addi.d a0, a0 to ori
  | .loongarch, 119 => some (0xffc003e0,0x28c00080,0x03400000,none)       -- ld.d from a0
  | .loongarch, 120 => some (0xfc0003e0,0x4c000020,0x03400000,none)       -- jirl by ra
  | _, _ => none

/-- The same for a variable of another module. -/
def importedForm : Machine → Nat → Option (Nat × Nat × Nat × Option Nat)
  | .loongarch, 111 => some (0xfe00001f,0x1a000004,0x1a000004,some 87)    -- pcalau12i a0
  | .loongarch, 112 => some (0xffc003ff,0x02c00084,0x28c00084,some 88)    -- addi.d a0, a0 to ld.d
  | .loongarch, code => descriptorForm .loongarch code
  | _, _ => none

/-- Other numbers that ask for a descriptor. -/
private def descriptors : Machine → List Nat
  | .aarch64 => [560,561,565,566,567,568]
  | .loongarch => [113,114,126]
  | _ => []

def descriptor (m : Machine) (target : Nat → Target) (c : Contribution) (r : Reloc) : Result (Option Change) := do
  let imported := (target r.symbol).leaves
  if imported && m != .loongarch then return none
  let bad := s!"unrecognized TLS instruction sequence for relocation type {r.code} in {c.name}"
  require (!(descriptors m).contains r.code) bad
  let some (mask,old,new,code) := (if imported then importedForm else descriptorForm) m r.code | return none
  require (r.offset+4 ≤ c.size && number c.data r.offset 4 &&& mask == old) bad
  return some (swap r new code)

/-- Restore the TOC pointer after a call that can leave the module. -/
def restore (target : Nat → Target) (c : Contribution) (r : Reloc) : Result (Option Change) := do
  if r.code != 10 || !(target r.symbol).leaves then return none
  let next := number c.data (r.offset+4) 4
  if next == 0xe8410018 then return none
  require (r.offset+8 ≤ c.size && next == 0x60000000)
    s!"call to {(target r.symbol).name} in {c.name} cannot restore the TOC pointer, recompile with -fPIC"
  return some ⟨r.offset+4,[0x18,0x00,0x41,0xe8],[r]⟩

def run (m : Machine) (alone shared : Bool) (c : Contribution) (target : Nat → Target) : Result Contribution := do
  if m == .x86 then
    if alone then Lower.run c fun i => ⟨(target i).name,(target i).near⟩ else return c
  else
    if !c.code || shared && m != .power then return c
    let mut data := c.data
    let mut relocs := #[]
    for r in c.relocs do
      match ← if m == .power then restore target c r else descriptor m target c r with
      | some x =>
        data := Lower.patch data x
        relocs := relocs ++ x.relocs.toArray
      | none => relocs := relocs.push r
    return {c with data, relocs}

end SystemLink.Edit
