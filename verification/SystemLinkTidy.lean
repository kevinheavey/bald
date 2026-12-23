import SystemLinkInput
import SystemLinkRules
import SystemLinkArmIndex

/-! Assemblers for RISC-V and LoongArch leave work to the linker, because
it may shorten code. This pass does that work for an object on its own,
before any address is known, so later stages see ordinary sections:

* Padding is as long as the worst case needs. Sections start at a
  multiple of their alignment, so the excess is known here and cut out.
* The distance between two labels is a chain of relocations of one field.
  Within a section it is now a constant. Otherwise the chain becomes one
  relocation with two symbols.
* The second relocation of a RISC-V address pair names the instruction
  with the first. It gets the symbol of that one.

Other objects need none of this and stay as they are. -/
namespace SystemLink.Tidy
open Relr.Elf

/-- The alignment that padding is for, its longest length, and the most
that may be used of it. -/
def padding (m : Machine) (r : Reloc) : Option (Nat × Nat × Nat) :=
  let n := r.addend.toNat
  match m, r.code with
  | .riscv, 43 => some (2^(n.log2+1),n,n)
  | .loongarch, 102 =>
    if r.symbol == 0 then some (n+4,n,n) else
      let align := 2^(n%256)
      some (align,align-4,if n/256 == 0 then align-4 else n/256)
  | _, _ => none

/-- Padding of `n` bytes in instructions. -/
def nops (m : Machine) (n : Nat) : List Nat :=
  match m with
  | .riscv => (if n%4 == 2 then [0x01,0x00] else []) ++ (List.replicate (n/4) [0x13,0x00,0x00,0x00]).flatten
  | _ => (List.replicate (n/4) m.nop).flatten

/-- Choose the cuts of a section, and the instructions left before each. -/
def cuts (m : Machine) (c : Contribution) : Result (List (Cut × List Nat)) := do
  let mut out := []
  let mut gone := 0
  let mut last := 0
  for r in c.relocs do
    let some (align,size,most) := padding m r | continue
    require (last ≤ r.offset && r.offset+size ≤ c.size && 2^align.log2 == align)
      s!"invalid alignment padding in {c.name}"
    require (c.align % align == 0) s!"section {c.name} is less aligned than its code"
    let at_ := r.offset-gone
    let need := (at_+align-1)/align*align - at_
    let need := if need ≤ most then need else 0
    require (need ≤ size && need % (if m == .riscv then 2 else 4) == 0) s!"invalid alignment padding in {c.name}"
    out := (⟨r.offset+need,r.offset+size⟩,nops m need) :: out
    gone := gone+(size-need)
    last := r.offset+size
  return out.reverse

/-- Cuts in order, each with its padding, from a position on. -/
def Ordered (size : Nat) : Nat → List (Cut × List Nat) → Prop
  | from_, [] => from_ ≤ size
  | from_, (c,pad) :: rest => from_+pad.length ≤ c.start ∧ c.start ≤ c.stop ∧ Ordered size c.stop rest

instance decidableOrdered (size : Nat) : (from_ : Nat) → (cs : List (Cut × List Nat)) → Decidable (Ordered size from_ cs)
  | _, [] => inferInstanceAs (Decidable (_ ≤ _))
  | _, (c,_) :: rest => @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (decidableOrdered size c.stop rest))

/-- Copy what is left, with fresh padding: the pieces before each cut. -/
def cutBytes (data : ByteArray) : Nat → List (Cut × List Nat) → ByteArray
  | from_, [] => data.extract from_ data.size
  | from_, (c,pad) :: rest =>
    data.extract from_ (c.start-pad.length) ++ ⟨(pad.map UInt8.ofNat).toArray⟩ ++ cutBytes data c.stop rest

/-- One step of label arithmetic. A width of zero means the low six bits. -/
inductive Step where
  | set | add | sub
  deriving DecidableEq, Inhabited

def step (m : Machine) (code : Nat) : Option (Step × Option Nat) :=
  match m, code with
  | .riscv, 33 => some (.add,some 1) | .riscv, 34 => some (.add,some 2)
  | .riscv, 35 => some (.add,some 4) | .riscv, 36 => some (.add,some 8)
  | .riscv, 37 => some (.sub,some 1) | .riscv, 38 => some (.sub,some 2)
  | .riscv, 39 => some (.sub,some 4) | .riscv, 40 => some (.sub,some 8)
  | .riscv, 52 => some (.sub,some 0) | .riscv, 53 => some (.set,some 0)
  | .riscv, 54 => some (.set,some 1) | .riscv, 55 => some (.set,some 2) | .riscv, 56 => some (.set,some 4)
  | .riscv, 60 => some (.set,none) | .riscv, 61 => some (.sub,none)
  | .loongarch, 47 => some (.add,some 1) | .loongarch, 48 => some (.add,some 2)
  | .loongarch, 50 => some (.add,some 4) | .loongarch, 51 => some (.add,some 8)
  | .loongarch, 52 => some (.sub,some 1) | .loongarch, 53 => some (.sub,some 2)
  | .loongarch, 55 => some (.sub,some 4) | .loongarch, 56 => some (.sub,some 8)
  | .loongarch, 105 => some (.add,some 0) | .loongarch, 106 => some (.sub,some 0)
  | .loongarch, 107 => some (.add,none) | .loongarch, 108 => some (.sub,none)
  | _, _ => none

private def lebSize (b : ByteArray) (p : Nat) : Nat → Nat
  | 0 => 0
  | fuel+1 => if bytes b p < 128 then 1 else 1 + lebSize b (p+1) fuel

private def leb (b : ByteArray) (p n : Nat) : Nat :=
  (List.range n).foldl (fun v i => v + bytes b (p+i) % 128 * 128^i) 0

private def put (b : ByteArray) (p : Nat) (xs : List Nat) : ByteArray :=
  xs.zipIdx.foldl (fun d (v,i) => d.set! (p+i) v.toUInt8) b

/-- Join the steps for one field. All must name the same width. -/
def fold (symbols : Array InputSymbol) (c : Contribution) (data : ByteArray) (steps : List (Step × Option Nat × Reloc)) :
    Result (ByteArray × Option Reloc) := do
  let some (first,width,r) := steps.head? | return (data,none)
  let bad := s!"unsupported label arithmetic in {c.name}"
  require (steps.all fun s => s.2.1 == width) bad
  let size := width.elim (lebSize data r.offset 10) (max 1)
  require (r.offset+size ≤ data.size) s!"relocation of {c.name} is outside the section"
  let old := match width with
    | none => leb data r.offset size
    | some 0 => number data r.offset 1 % 64
    | some n => number data r.offset n
  let start : Int := if first == .set then 0 else old
  let value := fun (q : Reloc) => (symbols[q.symbol]!.value : Int)+q.addend
  let store := fun (v : Int) => match width with
    | none => do
      require (0 ≤ v && v < 128^size) s!"label distance in {c.name} is out of range"
      return (put data r.offset ((List.range size).map fun i => v.toNat/128^i%128 + if i+1 < size then 128 else 0),none)
    | some 0 => return (put data r.offset [number data r.offset 1/64*64+(v%64).toNat],none)
    | some n => return (put data r.offset ((List.range n).map fun i => (v % 256^n).toNat/256^i%256),none)
  match steps with
  | [(op,_,p),(.sub,_,q)] =>
    let .inside place := symbols[q.symbol]!.location | throw bad
    require (op != .sub && symbols[q.symbol]!.binding == 0) bad
    -- Another file can supply the definition of a global name.
    if symbols[p.symbol]!.binding == 0 && symbols[p.symbol]!.location == .inside place then
      return ← store (start+value p-value q)
    let some n := width | throw bad
    require (n != 0) bad
    if place == c.index && value q == r.offset && (n == 4 || n == 8) then
      return (data,some {p with code := relativeCode n, addend := start+p.addend})
    return (data,some {p with code := differenceCode n, addend := start+p.addend-q.addend, less := some q.symbol})
  | _ => throw bad

/-- Join each chain. The rest keeps its order. -/
def chains (m : Machine) (symbols : Array InputSymbol) (c : Contribution) : Result Contribution := do
  if !c.relocs.any fun r => (step m r.code).isSome then return c
  let mut data := c.data
  let mut out := #[]
  let mut open_ : List (Step × Option Nat × Reloc) := []
  for r in c.relocs do
    if !open_.isEmpty && open_.head!.2.2.offset != r.offset then
      let (d,q) ← fold symbols c data open_.reverse
      data := d
      out := out ++ q.toArray
      open_ := []
    match step m r.code with
    | some (s,w) => open_ := (s,w,r) :: open_
    | none => out := out.push r
  let (d,q) ← fold symbols c data open_.reverse
  return {c with data := d, relocs := out ++ q.toArray}

/-- Give the second relocation of a pair the symbol of the first. -/
def pairs (symbols : Array InputSymbol) (c : Contribution) : Result Contribution := do
  let firsts := c.relocs.foldl (init := ({} : Std.HashMap Nat Reloc)) fun m r =>
    if (RiscV.pairValue r.code).isSome then m.insert r.offset r else m
  let relocs ← c.relocs.mapM fun r => do
    if ![24,25,63,64,65].contains r.code then return r
    let s := symbols[r.symbol]!
    let some first := firsts[s.value]? | throw s!"address pair in {c.name} lacks its first instruction"
    require (s.location == .inside c.index && r.addend == 0) s!"invalid address pair in {c.name}"
    return {r with code := RiscV.joined first.code r.code, symbol := first.symbol, addend := first.addend
                   base := some first.offset}
  return {c with relocs}

/-- A thread-local symbol of LoongArch has its general GOT entry read by
the low part of an ordinary access. -/
def generals (file : ObjectFile) (c : Contribution) : Contribution :=
  let has := fun r : Reloc => r.code == 95 || r.code == 97
  if !c.relocs.any has then c else
    let names := file.sections.foldl (init := ({} : Std.HashSet Nat)) fun s d =>
      d.relocs.foldl (fun s r => if has r then s.insert r.symbol else s) s
    {c with relocs := c.relocs.map fun r =>
      if r.code == 76 && names.contains r.symbol then {r with code := LoongArch.generalLow} else r}

/-- Cut the padding of one section. -/
def trim (c : Contribution) (cs : List (Cut × List Nat)) : Contribution :=
  let data := cutBytes c.data 0 cs
  let to := shift (cs.map (·.1))
  {c with data, size := data.size, relocs := c.relocs.map fun r => {r with offset := to r.offset}}

def run (file : ObjectFile) : Result ObjectFile := label file.path do
  let m := file.machine
  if m == .i386 then
    -- An access to the GOT can name a register that holds the table or not.
    let mark := fun (c : Contribution) (r : Reloc) =>
      if (r.code == 3 || r.code == 43) && I386.absolute c.data r.offset then {r with code := r.code+I386.bare} else r
    return {file with sections := file.sections.map fun c => {c with relocs := c.relocs.map (mark c)}}
  if m == .arm then return Arm.close file
  if m == .s390 then
    let mark := fun (c : Contribution) (r : Reloc) =>
      if r.code == 20 && S390.address c.data r.offset then {r with code := 19} else r
    return {file with sections := file.sections.map fun c => {c with relocs := c.relocs.map (mark c)}}
  if m == .m68k || m == .ppc32 || m == .sparc then
    let caller := file.symbols.findIdx fun s => s.name == "__tls_get_addr"
    let relocs ← file.sections.mapM fun c => c.relocs.mapM fun r => do
      if m == .m68k && 7 ≤ r.code && r.code < 10 && file.symbols[r.symbol]!.name == "_GLOBAL_OFFSET_TABLE_" then
        return {r with code := r.code+M68k.table}
      if m == .ppc32 && Ppc32.longCall r.code && r.addend ≥ 0x8000 then
        let own := file.symbols.findIdx fun s => s.kind == 3 && match s.location with
          | .inside n => file.sections[n]!.name == ".got2"
          | _ => false
        require (own < file.symbols.size) s!"relocation type {r.code} in {c.name} counts from .got2, which has no symbol"
        return {r with code := r.code+0x20000, less := some own}
      if m == .ppc32 && Ppc32.pointed r.code then return {r with addend := 0}
      if m == .sparc && Sparc.calls r.code then
        require (caller < file.symbols.size) "a thread-local access calls __tls_get_addr, which is not a symbol of the file"
        return {r with code := Sparc.call, symbol := caller, addend := 0}
      return r
    return {file with sections := file.sections.mapIdx fun i c => {c with relocs := relocs[i]!}}
  if m != .riscv && m != .loongarch then return file
  let work ← file.sections.mapM (cuts m)
  let mut sections := #[]
  for c in file.sections, cs in work do
    if cs.isEmpty then sections := sections.push c else
      let d := trim c cs
      require (decide (Ordered c.data.size 0 cs) && d.data.size == shift (cs.map (·.1)) c.size) s!"cannot shorten {c.name}"
      sections := sections.push {d with relocs := d.relocs.filter fun r => (padding m r).isNone}
  let maps := work.map fun cs => shift (cs.map (·.1))
  let symbols := file.symbols.map fun s => match s.location with
    | .inside n => if work[n]!.isEmpty then s else
      {s with value := maps[n]! s.value, size := maps[n]! (s.value+s.size) - maps[n]! s.value}
    | _ => s
  -- An offset from the start of a section moves like a label.
  let moved := fun (r : Reloc) =>
    let s := file.symbols[r.symbol]!
    match s.location with
    | .inside n => if s.kind == 3 && r.addend > 0 && !work[n]!.isEmpty then
        {r with addend := maps[n]! r.addend.toNat} else r
    | _ => r
  let final ← sections.mapM fun c => do
    let c ← chains m symbols {c with relocs := c.relocs.map moved}
    if m == .riscv then pairs symbols c else return c
  let file := {file with sections := final, symbols, cuts := work.map (List.map Prod.fst)}
  return {file with sections := file.sections.map (generals file)}

end SystemLink.Tidy
