import WasmLinkMeaning
import WasmLinkValidToken

/-! Which fields of a function body a linker may fill in, and what an engine reads after it has.

`related` says that a body and its relocations fit together: each index of something that a linker renumbers has a relocation that
names the same thing, and no relocation is anywhere else. Clang's and rustc's objects meet it. LLD checks the same values in its
debug builds. Without it, no linker could know what to do with an index.

`body_moved`: a body that a linker has filled in (`Same`) decodes to the same code, with the new numbers in the place of the old. -/
namespace WasmLink.Meaning
open CoreLink

/-! ## Fields -/

/-- What a number in the code stands for. -/
inductive Slot where
  | func
  /-- The operand of `ref.func`. -/
  | reference
  | type
  /-- The type of a block, which is read as a signed number. -/
  | block
  | global
  /-- The operand of `global.set`. -/
  | assigned
  | table | tag
  /-- The value of an `i32.const` or `i64.const`. -/
  | const (bits : Nat)
  /-- The offset of a memory access. -/
  | offset
  deriving DecidableEq, Repr

/-- The imports in the index space of a kind of symbol. -/
def importTest : SymbolKind → External → Bool
  | .func => isFunc | .global => isGlobal | .table => isTable | .tag => isTag
  | _ => fun _ => false

/-- The number of a symbol in its index space. -/
def indexOf (m : Module) (s : Symbol) : Option Nat :=
  match s.definition, s.import_ with
  | .index n, _ => some n
  | .undefined, some i => some ((m.imports.toList.take i).countP fun x => importTest s.kind x.item)
  | _, _ => none

/-- Import `n` of an index space comes from the table of addresses that a loader fills. -/
def loaded (m : Module) (n : Nat) : Bool := ((importsOf m isGlobal)[n]?).any fun i => i.module.startsWith "GOT."

/-- The relocation names what the number in the field already says. -/
def Slot.takes (o : ObjectFile) (n : Nat) (fx : Fixup) (slot : Slot) : Bool :=
  let named (kind : SymbolKind) := match fx.target with
    | .symbol i => (o.symbols[i]?).any fun s => s.kind = kind && indexOf o.module s = some n
    | .type _ => false
  match slot with
  | .func | .reference => fx.kind = 0 && named .func
  | .type | .block => fx.kind = 6 && fx.target = .type n
  | .global => fx.kind = 7 && (named .global || loaded o.module n && match fx.target with
      | .symbol i => (o.symbols[i]?).any fun s => s.kind = .func || s.kind = .data
      | .type _ => false)
  | .assigned => fx.kind = 7 && named .global
  | .table => fx.kind = 20 && named .table
  | .tag => fx.kind = 10 && named .tag
  | .const bits => (field? fx.kind).any fun x => x.1 = ⟨.sleb, bits⟩
  | .offset => fx.kind = 3 || fx.kind = 14 && wideMemory o.module

/-- The number can stay as it is. Code for engines without reference types calls through table 0 without a relocation. `zero` says
whether that counts. -/
def Slot.bare (zero : Bool) (n : Nat) : Slot → Bool
  | .const _ | .offset => true
  | .table => zero && n = 0
  | _ => false

/-- The position after a number. -/
def after (b : ByteArray) (p : Nat) : Nat := match Decode.u32 b p with
  | .ok (_, q) => q
  | .error _ => p

def numberAt (b : ByteArray) (p : Nat) : Nat := match Decode.u32 b p with
  | .ok (n, _) => n
  | .error _ => 0

/-- The byte at a position. -/
def byteOf (b : ByteArray) (p : Nat) : Option UInt8 := b.data[p]?

theorem byteOf_left {b p} : byteOf b p = (left b p).head? := by simp [byteOf, left]

theorem byteOf_of {b p c r} (h : left b p = c::r) : byteOf b p = some c := by rw [byteOf_left, h]; rfl

/-- The type of a block, unless it is spelled out in one byte. -/
def blockSlot (b : ByteArray) (p : Nat) : List (Nat × Slot) := match byteOf b p with
  | some c => if 0x40 ≤ c.toNat ∧ c.toNat < 0x80 then [] else [(p, .block)]
  | none => []

/-- The tags of the clauses of a `try_table`. -/
def catchSlots (b : ByteArray) : Nat → Nat → List (Nat × Slot)
  | 0, _ => []
  | n+1, p => match byteOf b p with
    | some c => if c.toNat < 2 then (p+1, .tag)::catchSlots b n (after b (after b (p+1))) else catchSlots b n (after b (p+1))
    | none => []

/-- The offset of a memory access, given the position of its flags. -/
def accessSlot (b : ByteArray) (p : Nat) : List (Nat × Slot) := [(if numberAt b p/64 == 1 then after b (after b p) else after b p, .offset)]

/-- The numbers of an instruction at position `p`, each with its position. -/
def slots (b : ByteArray) (p : Nat) : List (Nat × Slot) :=
  match byteOf b p with
  | none => []
  | some x =>
    let q := p+1
    match x.toNat with
    | 0x02 | 0x03 | 0x04 | 0x06 => blockSlot b q
    | 0x07 | 0x08 => [(q, .tag)]
    | 0x10 | 0x12 => [(q, .func)]
    | 0xd2 => [(q, .reference)]
    | 0x11 | 0x13 => [(q, .type), (after b q, .table)]
    | 0x14 | 0x15 => [(q, .type)]
    | 0x1f => blockSlot b q ++ match readBlockType b q with
      | .ok (_, r) => catchSlots b (numberAt b r) (after b r)
      | .error _ => []
    | 0x23 => [(q, .global)]
    | 0x24 => [(q, .assigned)]
    | 0x25 | 0x26 => [(q, .table)]
    | 0x41 => [(q, .const 32)]
    | 0x42 => [(q, .const 64)]
    | 0xfc =>
      let r := after b q
      match numberAt b q with
      | 14 => [(r, .table), (after b r, .table)]
      | 15 | 16 | 17 => [(r, .table)]
      | _ => []
    | 0xfd => if numberAt b q ≤ 11 ∨ 84 ≤ numberAt b q ∧ numberAt b q ≤ 93 then accessSlot b (after b q) else []
    | 0xfe => if numberAt b q ≤ 2 ∨ 16 ≤ numberAt b q then accessSlot b (after b q) else []
    | x => if 0x28 ≤ x ∧ x ≤ 0x3e then accessSlot b q else []

/-- Go through the numbers and the relocations side by side. What is left are the relocations after this instruction. -/
def fills (o : ObjectFile) (zero : Bool) (b : ByteArray) : List (Nat × Slot) → List Fixup → Option (List Fixup)
  | [], fs => some fs
  | (p, s)::ss, [] => if s.bare zero (numberAt b p) then fills o zero b ss [] else none
  | (p, s)::ss, fx::fs =>
    if fx.offset = p then if s.takes o (numberAt b p) fx then fills o zero b ss fs else none
    else if s.bare zero (numberAt b p) then fills o zero b ss (fx::fs) else none

def BlockType.still : BlockType → Bool
  | .result t => t.flat
  | _ => true

/-- The instruction has no index that relocations cannot reach: of a type inside of another, of a memory other than the
first, or of a segment. -/
def Op.still : WasmLink.Op → Bool
  | .plain ins outs => ins.all ValType.flat && outs.all ValType.flat
  | .const t | .arith t => t.flat
  | .selectAs ts => ts.all ValType.flat
  | .access ins outs _ _ a => ins.all ValType.flat && outs.all ValType.flat && a.memory == 0
  | .memorySize i | .memoryGrow i | .memoryFill i => i == 0
  | .memoryCopy i j => i == 0 && j == 0
  | .refNull h => h < 0
  | .tableInit _ _ | .elemDrop _ | .memoryInit _ _ | .dataDrop _ => false
  | _ => true

def Token.still : Token → Bool
  | .op x => Op.still x
  | .block t | .loop t | .if t | .try t | .tryTable t _ => BlockType.still t
  | _ => true

/-- The instruction names nothing that a linker could renumber. -/
def Op.quiet : WasmLink.Op → Bool
  | .access .. | .call _ | .callIndirect .. | .callRef _ | .returnCall _ | .returnCallIndirect .. | .returnCallRef _ | .throw _
  | .globalGet _ | .globalSet _ | .tableGet _ | .tableSet _ | .tableSize _ | .tableGrow _ | .tableFill _ | .tableCopy .. | .refFunc _ => false
  | _ => true

def BlockType.quiet : BlockType → Bool
  | .type _ => false
  | _ => true

def Token.quiet : Token → Bool
  | .op x => Op.quiet x
  | .block t | .loop t | .if t | .try t => BlockType.quiet t
  | .tryTable t cs => BlockType.quiet t && cs.all (·.tag.isNone)
  | .catch tag => tag.isNone
  | _ => true

/-- `related` from position `p`. `n` bounds the steps. -/
def relatedFrom (o : ObjectFile) (zero : Bool) (b : ByteArray) : Nat → Nat → List Fixup → Bool
  | 0, _, _ => false
  | n+1, p, fs => match readToken b p with
    | .error _ => false
    | .ok (t, q) => Token.still t && (!(slots b p).isEmpty || Token.quiet t) && (fills o zero b (slots b p) fs).any fun rest =>
      if q < b.size then rest.head?.all (q ≤ ·.offset) && relatedFrom o zero b n q rest else rest.isEmpty

/-- The declared locals of a body, and where its code starts. -/
def readLocals (b : ByteArray) : Result (Array ValType × Nat) := (do localsFrom (← Decode.u32) #[] : Get (Array ValType)) b 0

/-- Each index in a function body has a relocation that says what it stands for, and nothing else has one. -/
def related (o : ObjectFile) (b : ByteArray) (fixups : List Fixup) (zero : Bool := true) : Bool :=
  match readLocals b with
  | .error _ => false
  | .ok (locals, p) => locals.all ValType.flat && fixups.head?.all (p ≤ ·.offset) && relatedFrom o zero b (b.size+1) p fixups

end WasmLink.Meaning
