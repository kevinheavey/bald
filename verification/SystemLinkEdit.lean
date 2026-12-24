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
  /-- For branches between the instruction sets of ARM. -/
  arm : Arm.Target := ⟨none,false⟩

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

namespace X32

/-- A static program has no `__tls_get_addr`. The call and the instruction before it load
the thread pointer, and the first form adds the offset. -/
private def called (c : Contribution) (target : Nat → Lower.Target) (r s : Reloc) : Option Change := do
  guard ((target s.symbol).name == "__tls_get_addr" && Lower.before c r.offset 3 == [0x48,0x8d,0x3d])
  let next := Lower.after c (r.offset+4) 5
  -- movl %fs:0, %eax
  let load := [0x64,0x8b,0x04,0x25,0,0,0,0]
  let start := r.offset-3
  if r.code == 19 then
    guard (s.offset == r.offset+8 && ([[0x66,0x66,0x48,0xe8],[0x66,0x48,0xff,0x15]].contains (next.take 4)))
    -- leaq x@tpoff(%rax), %rax
    return ⟨start,load ++ [0x48,0x8d,0x80,0,0,0,0],[{offset := start+11, code := 23, symbol := r.symbol, addend := 0}]⟩
  if next.take 1 == [0xe8] then
    guard (s.offset == r.offset+5)
    return ⟨start,[0x0f,0x1f,0x40,0] ++ load,[]⟩
  guard (next.take 2 == [0xff,0x15] && s.offset == r.offset+6)
  return ⟨start,[0x0f,0x1f,0x44,0,0] ++ load,[]⟩

/-- An address has four bytes, so a load of one through the GOT needs no REX.W prefix. -/
private def load (c : Contribution) (r : Reloc) : Option Change := do
  let changed : Option Change := some ⟨r.offset-2,[0x8d],[{r with code := 2}]⟩
  match r.code, Lower.before c r.offset 3, Lower.before c r.offset 2 with
  | 42, [rex,0x8b,m], _ => if rex/16 == 4 && m &&& 0xc7 == 5 && !Lower.prefixed c (r.offset-3) then changed else none
  | 41, _, [0x8b,m] => if m &&& 0xc7 == 5 && !Lower.prefixed c (r.offset-2) then changed else none
  | _, _, _ => none

private def step (c : Contribution) (target : Nat → Lower.Target) :
    List Reloc → List Change → Array Reloc → Result (List Change × Array Reloc)
  | [], cs, out => .ok (cs,out)
  | r::rest, cs, out =>
    let bad : Result (List Change × Array Reloc) := .error s!"unrecognized TLS instruction sequence for relocation type {r.code} in {c.name}"
    if r.code == 19 || r.code == 20 then
      match rest with
      | s::tail => match called c target r s with
        | some x => step c target tail (x::cs) (out ++ x.relocs.toArray)
        | none => bad
      | [] => bad
    else if r.code == 21 then step c target rest cs (out.push {r with code := 23})
    else step c target rest cs (out.push r)

/-- The startup code reads the GOT before anything has relocated it. Nothing processes a descriptor. -/
def run (c : Contribution) (target : Nat → Lower.Target) : Result Contribution := do
  if !c.code then return c
  let (cs,all) ← step c target c.relocs.toList [] #[]
  let c := {c with data := cs.foldl Lower.patch c.data}
  let mut data := c.data
  let mut relocs := #[]
  for r in all do
    require (![34,35,45,48,51].contains r.code) s!"unrecognized TLS instruction sequence for relocation type {r.code} in {c.name}"
    match if r.addend == -4 && (target r.symbol).near then (Lower.direct c r).or (load c r) else none with
    | some x =>
      data := Lower.patch data x
      relocs := relocs ++ x.relocs.toArray
    | none => relocs := relocs.push r
  return {c with data, relocs}

end X32

namespace I386

/-- A static program has no `___tls_get_addr`. The call and the instruction
before it load the thread pointer, and the first form adds the offset. -/
private def called (c : Contribution) (target : Nat → Lower.Target) (r s : Reloc) : Option Change := do
  guard ((target s.symbol).name == "___tls_get_addr")
  let next := Lower.after c (r.offset+4) 6
  -- lea x@tlsgd(,%reg,1), %eax, or lea x@tlsgd(%reg), %eax
  let indexed := match Lower.before c r.offset 3 with
    | [0x8d,0x04,i] => i &&& 0xc7 == 0x05
    | _ => false
  let based := match Lower.before c r.offset 2 with
    | [0x8d,m] => m &&& 0xf8 == 0x80 && m != 0x84
    | _ => false
  guard (indexed || based)
  let start := if indexed then r.offset-3 else r.offset-2
  -- call by distance or through the GOT
  let (width,field) ← match next with
    | 0xe8::_ => some (5,1)
    | 0x67::0xe8::_ => some (6,2)
    | 0xff::m::_ => if m &&& 0xf8 == 0x90 then some (6,2) else none
    | _ => none
  guard (s.offset == r.offset+4+field)
  let size := r.offset+4+width-start
  -- mov %gs:0, %eax
  let load := [0x65,0xa1,0,0,0,0]
  if r.code == 19 then return ⟨start,load ++ List.replicate (size-6) 0x90,[]⟩
  let size := if size == 11 && next[5]? == some 0x90 then 12 else size
  guard (size == 12)
  -- lea x@ntpoff(%eax), %eax
  return ⟨start,load ++ [0x8d,0x80,0,0,0,0],[{offset := start+8, code := 17, symbol := r.symbol, addend := 0}]⟩

/-- Every access gets the offset from the thread pointer. A descriptor's
`lea x@tlsdesc(%ebx), %eax` becomes `lea x@ntpoff, %eax`, and its call has
nothing left to do. -/
private def step (c : Contribution) (target : Nat → Lower.Target) :
    List Reloc → List Change → Array Reloc → Result (List Change × Array Reloc)
  | [], cs, out => .ok (cs,out)
  | r::rest, cs, out =>
    let bad : Result (List Change × Array Reloc) := .error s!"unrecognized TLS instruction sequence in {c.name}"
    if r.code == 18 || r.code == 19 then
      match rest with
      | s::tail => match called c target r s with
        | some x => step c target tail (x::cs) (out ++ x.relocs.toArray)
        | none => bad
      | [] => bad
    else if r.code == 32 then step c target rest cs (out.push {r with code := 17})
    else if r.code == 39 then
      match Lower.before c r.offset 2 with
      | [0x8d,m] =>
        if m &&& 0xf8 == 0x80 && m != 0x84 then
          step c target rest (⟨r.offset-1,[0x05],[]⟩::cs) (out.push {r with code := 17})
        else bad
      | _ => bad
    else if r.code == 40 then
      if Lower.after c r.offset 2 == [0xff,0x10] then step c target rest (⟨r.offset,[0x66,0x90],[]⟩::cs) out else bad
    else step c target rest cs (out.push r)

def run (c : Contribution) (target : Nat → Lower.Target) : Result Contribution := do
  if !c.code then return c
  let (cs,relocs) ← step c target c.relocs.toList [] #[]
  return {c with data := cs.foldl Lower.patch c.data, relocs}

end I386

/-! A static program on s390x or SPARC has no function that finds thread-local
storage. Every instruction of an access has a relocation of its own, and can
change by itself. -/

private def bytes4 (word : Nat) : List Nat := [word/2^24%256,word/2^16%256,word/2^8%256,word%256]

namespace S390

/-- The constants in front of the calls become offsets from the thread pointer,
and that of the module zero. The calls do nothing. -/
def run (c : Contribution) : Contribution := Id.run do
  let mut data := c.data
  let mut relocs := #[]
  let calls := c.relocs.filterMap fun r => if r.code == 38 || r.code == 39 then some (r.offset+2) else none
  for r in c.relocs do
    match r.code with
    | 40 => relocs := relocs.push {r with code := 50}
    | 41 => relocs := relocs.push {r with code := 51}
    | 52 => relocs := relocs.push {r with code := 50}
    | 53 => relocs := relocs.push {r with code := 51}
    | 45 => data := Lower.patch data ⟨r.offset,List.replicate 4 0,[]⟩
    | 46 => data := Lower.patch data ⟨r.offset,List.replicate 8 0,[]⟩
    -- brcl 0, .
    | 38 | 39 => data := Lower.patch data ⟨r.offset,[0xc0,0x04,0,0,0,0],[]⟩
    | _ => if !(r.code == 20 && calls.contains r.offset) then relocs := relocs.push r
  return {c with data, relocs}

end S390

namespace Sparc

/-- A load through the GOT of an address in this file becomes the addition of its
distance from the GOT. It has to, as an entry has no room for an addend. -/
def direct (c : Contribution) (near : Nat → Bool) : Result Contribution := do
  let mut data := c.data
  let mut relocs := #[]
  for r in c.relocs do
    if !(82 ≤ r.code && r.code < 85 && near r.symbol) then
      require (!(r.code == 82 || r.code == 83) || r.addend == 0) s!"GOT access with an addend in {c.name}"
      relocs := relocs.push r
    else if r.code == 84 then
      -- ldx [%a+%b], %c to add %a, %b, %c
      let word := Machine.sparc.read c.data r.offset 4
      data := Lower.patch data ⟨r.offset,bytes4 (0x80000000 ||| word &&& 0x3e07c01f),[]⟩
    else relocs := relocs.push {r with code := r.code-2}
  return {c with data, relocs}

/-- The upper part, the lower part, the addition of the GOT pointer, and the call. -/
def run (c : Contribution) : Contribution := Id.run do
  let nop := 0x01000000
  -- The thread pointer is in %g7.
  let base := fun (word : Nat) => word - word/2^14%32*2^14 + 7*2^14
  let mut data := c.data
  let mut relocs := #[]
  for r in c.relocs do
    let word := Machine.sparc.read c.data r.offset 4
    let to := fun (code : Nat) => #[{r with code}]
    let (word,new) := match r.code with
      | 56 => (word,to 72)
      -- add becomes xor
      | 57 => (word ||| 0x00180000,to 73)
      | 58 | 66 => (base word,#[])
      | 60 | 61 | 0x10012 => (nop,#[])
      -- clr %o0
      | 62 => (0x90100000,#[])
      | 64 => (word,to 72)
      | 65 => (word,to 73)
      | _ => (word,#[r])
    data := Lower.patch data ⟨r.offset,if new == #[r] then [] else bytes4 word,[]⟩
    relocs := relocs ++ new
  return {c with data, relocs}

end Sparc

/-- `sheds` says that the program has to do without `__tls_get_addr`. -/
def run (m : Machine) (alone shared moves sheds : Bool) (c : Contribution) (target : Nat → Target) : Result Contribution := do
  if m == .x86 then
    let target' := fun i => (⟨(target i).name,(target i).near⟩ : Lower.Target)
    if alone then Lower.run c target' else if sheds then Lower.runShed c target' fun i => (target i).leaves else return c
  else if m == .i386 then
    if alone && !shared then I386.run c fun i => ⟨(target i).name,(target i).near⟩ else return c
  else if m == .arm then
    -- Unwind tables call the personality routine of a library by way of the PLT.
    if !c.code then return {c with relocs := c.relocs.map fun r =>
      if r.code == 42 && (target r.symbol).arm.entry then {r with code := Arm.exchange+42} else r}
    let mut data := c.data
    let mut relocs := #[]
    for r in c.relocs do
      match ← Arm.branch c (fun i => (target i).arm) r with
      | some x =>
        data := Lower.patch data x
        relocs := relocs ++ x.relocs.toArray
      | none => relocs := relocs.push r
    return {c with data, relocs}
  else if m == .ppc32 then
    let relocs ← c.relocs.mapM fun r => do
      if !Ppc32.longCall r.code then return r
      return if moves then {r with code := r.code+0x10000} else r
    return {c with relocs}
  else if m == .s390 then return if alone then S390.run c else c
  else if m == .sparc then Sparc.direct (if alone then Sparc.run c else c) fun i => (target i).near && !(target i).leaves
  else if m == .x32 then
    if alone then X32.run c fun i => ⟨(target i).name,(target i).near⟩ else return c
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
