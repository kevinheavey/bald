import WasmLinkInput

/-! What each R_WASM relocation type means: the number that it asks for, the
field that holds the number and the range that the field allows. See
clanker-docs/link-wasm-reloc.md. -/
namespace WasmLink
open CoreLink

/-- The numbers that a relocation can mention, as they are in the finished
module. A shared module counts its addresses and slots from zero, which are
also its bases, and the code adds the real bases when it runs. -/
structure Meaning where
  /-- The output index of the function, type, global, tag or table. For a
  function or data symbol in a global's place, this is the global that
  holds its address. -/
  index : Nat := 0
  /-- The function's place in the indirect function table. -/
  slot : Nat := 0
  address : Nat := 0
  /-- Of a function from the start of the code section's contents, or of
  a custom section's contents from the start of the joined section. -/
  position : Nat := 0
  tableBase : Nat := 0
  memoryBase : Nat := 0
  /-- The start of the initial thread-local block. -/
  threadBase : Nat := 0
  /-- The address of the field itself. -/
  place : Nat := 0
  deriving Repr, Inhabited

inductive Value where
  | index
  | slot
  /-- slot - tableBase -/
  | slotFromBase
  /-- address + A -/
  | address
  /-- address + A - memoryBase -/
  | addressFromBase
  /-- address + A - threadBase -/
  | threadOffset
  /-- address + A - place -/
  | distance
  /-- position + A -/
  | position
  deriving DecidableEq, Repr

def Value.compute (m : Meaning) (addend : Int) : Value → Int
  | .index => m.index
  | .slot => m.slot
  | .slotFromBase => (m.slot : Int) - m.tableBase
  | .address => m.address + addend
  | .addressFromBase => m.address + addend - m.memoryBase
  | .threadOffset => m.address + addend - m.threadBase
  | .distance => m.address + addend - m.place
  | .position => m.position + addend

/-- The result for a weak symbol that nothing defines. The program must
find a null address, whatever the addend. Code that adds a base gets one
only if the linker knows the base, so not in a `movable` module. An index has
to exist, so a call needs a stub function. Positions and thread-local
variables have no null. -/
def Value.absent (m : Meaning) (movable : Bool) : Value → Option Int
  | .slot | .address | .distance => some 0
  | .slotFromBase => if movable then none else some (-(m.tableBase : Int))
  | .addressFromBase => if movable then none else some (-(m.memoryBase : Int))
  | .index | .threadOffset | .position => none

/-- How a number is written. Every LEB field is padded to the longest form
of its type, so that filling it in moves nothing. -/
structure Field where
  leb : Bool
  /-- 64 bits instead of 32. -/
  wide : Bool
  signed : Bool
  deriving DecidableEq, Repr

inductive Fit where
  /-- The field must hold the number itself. -/
  | exact
  /-- The number is used in address arithmetic, which wraps at the width
  of an address. -/
  | pointer
  deriving DecidableEq, Repr

structure Rule where
  value : Value
  field : Field
  fit : Fit
  /-- The kinds of symbol it can name. None means a type index. -/
  targets : List SymbolKind
  /-- Whether the record states an addend. -/
  adds : Bool
  deriving DecidableEq, Repr

def uleb32 : Field := ⟨true,false,false⟩
def sleb32 : Field := ⟨true,false,true⟩
def uleb64 : Field := ⟨true,true,false⟩
def sleb64 : Field := ⟨true,true,true⟩
def u32 : Field := ⟨false,false,false⟩
def s32 : Field := ⟨false,false,true⟩
def u64 : Field := ⟨false,true,false⟩
def s64 : Field := ⟨false,true,true⟩

def rule : Nat → Option Rule
  | 0 => some ⟨.index,uleb32,.exact,[.func],false⟩             -- FUNCTION_INDEX_LEB
  | 1 => some ⟨.slot,sleb32,.pointer,[.func],false⟩            -- TABLE_INDEX_SLEB
  | 2 => some ⟨.slot,u32,.pointer,[.func],false⟩               -- TABLE_INDEX_I32
  | 3 => some ⟨.address,uleb32,.exact,[.data],true⟩            -- MEMORY_ADDR_LEB
  | 4 => some ⟨.address,sleb32,.pointer,[.data],true⟩          -- MEMORY_ADDR_SLEB
  | 5 => some ⟨.address,u32,.pointer,[.data],true⟩             -- MEMORY_ADDR_I32
  | 6 => some ⟨.index,uleb32,.exact,[],false⟩                  -- TYPE_INDEX_LEB
  | 7 => some ⟨.index,uleb32,.exact,[.global,.func,.data],false⟩ -- GLOBAL_INDEX_LEB
  | 8 => some ⟨.position,u32,.exact,[.func],true⟩              -- FUNCTION_OFFSET_I32
  | 9 => some ⟨.position,u32,.exact,[.section_],true⟩          -- SECTION_OFFSET_I32
  | 10 => some ⟨.index,uleb32,.exact,[.tag],false⟩             -- TAG_INDEX_LEB
  | 11 => some ⟨.addressFromBase,sleb32,.pointer,[.data],true⟩ -- MEMORY_ADDR_REL_SLEB
  | 12 => some ⟨.slotFromBase,sleb32,.pointer,[.func],false⟩   -- TABLE_INDEX_REL_SLEB
  | 13 => some ⟨.index,u32,.exact,[.global,.func,.data],false⟩ -- GLOBAL_INDEX_I32
  | 14 => some ⟨.address,uleb64,.exact,[.data],true⟩           -- MEMORY_ADDR_LEB64
  | 15 => some ⟨.address,sleb64,.pointer,[.data],true⟩         -- MEMORY_ADDR_SLEB64
  | 16 => some ⟨.address,u64,.pointer,[.data],true⟩            -- MEMORY_ADDR_I64
  | 17 => some ⟨.addressFromBase,sleb64,.pointer,[.data],true⟩ -- MEMORY_ADDR_REL_SLEB64
  | 18 => some ⟨.slot,sleb64,.pointer,[.func],false⟩           -- TABLE_INDEX_SLEB64
  | 19 => some ⟨.slot,u64,.pointer,[.func],false⟩              -- TABLE_INDEX_I64
  | 20 => some ⟨.index,uleb32,.exact,[.table],false⟩           -- TABLE_NUMBER_LEB
  | 21 => some ⟨.threadOffset,sleb32,.pointer,[.data],true⟩    -- MEMORY_ADDR_TLS_SLEB
  | 22 => some ⟨.position,u64,.exact,[.func],true⟩             -- FUNCTION_OFFSET_I64
  | 23 => some ⟨.distance,s32,.pointer,[.data],true⟩           -- MEMORY_ADDR_LOCREL_I32
  | 24 => some ⟨.slotFromBase,sleb64,.pointer,[.func],false⟩   -- TABLE_INDEX_REL_SLEB64
  | 25 => some ⟨.threadOffset,sleb64,.pointer,[.data],true⟩    -- MEMORY_ADDR_TLS_SLEB64
  | 26 => some ⟨.index,u32,.exact,[.func],false⟩               -- FUNCTION_INDEX_I32
  | 27 => some ⟨.distance,s64,.pointer,[.data],true⟩           -- MEMORY_ADDR_LOCREL_I64
  | _ => none

/-- Whether the rule can name this target. `kind` is the symbol's kind. -/
def Rule.accepts (r : Rule) : Option SymbolKind → Bool
  | none => r.targets.isEmpty
  | some kind => r.targets.contains kind

/-! ## Fields -/

def Field.bits (f : Field) : Nat := if f.wide then 64 else 32

/-- The number of bytes that the relocation reserves. -/
def Field.width (f : Field) : Nat :=
  match f.leb, f.wide with
  | true, false => 5
  | true, true => 10
  | false, false => 4
  | false, true => 8

def Field.base (f : Field) : Nat := if f.leb then 128 else 256

/-- The only integer below `m` in size that is congruent to `v`, taking
the upper half as negative when `signed`. -/
def wrap (signed : Bool) (m : Nat) (v : Int) : Int :=
  if signed ∧ (m : Int) ≤ 2*(v % m) then v % m - m else v % m

/-- What a reader of the field finds once `v` is stored in it. -/
def Field.number (f : Field) (v : Int) : Int := wrap f.signed (2^f.bits) v

/-- Digits of `v`, lowest first. Those above the first `n` are lost. -/
def digits (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, v => v % base :: digits base n (v / base)

def total (base : Nat) : List Nat → Nat
  | [] => 0
  | d :: rest => d + base * total base rest

/-- Every byte of a LEB number but the last has its top bit set. -/
def mark : List Nat → List UInt8
  | [] => []
  | [d] => [UInt8.ofNat d]
  | d :: rest => UInt8.ofNat (d+128) :: mark rest

/-- The digits of a LEB number that takes up all of the bytes. -/
def unmark : List UInt8 → Option (List Nat)
  | [] => none
  | [b] => if b.toNat < 128 then some [b.toNat] else none
  | b :: rest => if b.toNat < 128 then none else (unmark rest).map ((b.toNat - 128) :: ·)

def Field.encode (f : Field) (v : Int) : List UInt8 :=
  let ds := digits f.base f.width (f.number v % (f.base^f.width : Nat)).toNat
  if f.leb then mark ds else ds.map UInt8.ofNat

/-- Read a field as an engine does. A LEB number may be shorter than the
padded form, which --compress-relocations uses, but must fit its type. -/
def Field.read (f : Field) (bytes : List UInt8) : Option Int :=
  if bytes.length > f.width ∨ (!f.leb ∧ bytes.length ≠ f.width) then none else
  match if f.leb then unmark bytes else some (bytes.map UInt8.toNat) with
  | none => none
  | some ds =>
    let v := wrap f.signed (f.base^ds.length) (total f.base ds)
    if f.number v = v then some v else none

/-- Whether a value may be stored. `memory64` says how wide addresses are.
With 32-bit addresses every pointer wraps where the program's own arithmetic
does. A 32-bit field for a 64-bit address must keep the whole value, for
code that extends it with or without a sign. -/
def Rule.fits (r : Rule) (memory64 : Bool) (v : Int) : Bool :=
  match r.fit with
  | .exact => decide (r.field.number v = v)
  | .pointer => r.field.wide || !memory64 ||
      decide ((if r.field.signed then -(2^31) else 0) ≤ v ∧ v < 2^32)

/-! ## Filling a field in -/

/-- What became of the symbol that a relocation names. -/
inductive Found where
  | defined
  /-- Weak, with no definition in any input. -/
  | absent
  /-- Its definition is not in the output. Only custom sections can still
  mention it. -/
  | dropped
  deriving DecidableEq, Repr

/-- The number that stands for a missing definition in a custom section.
Minus one would end a range or location list, and minus two cannot be an
address either. A list of functions with an attribute (`annotate` in C) has
no addends, and zero would name a function. -/
def tombstone (section_ : String) (addend : Int) : Int :=
  if section_ == ".debug_ranges" || section_ == ".debug_loc" then -2
  else if section_.startsWith ".debug_" || section_.startsWith "llvm.func_attr." then -1
  else addend

/-- One relocated field. -/
structure Request where
  kind : Nat
  /-- The kind of the symbol, or none for a type index. -/
  target : Option SymbolKind
  addend : Int := 0
  found : Found := .defined
  meaning : Meaning := {}
  /-- The name of the custom section that holds the field, if one does. -/
  custom : Option String := none
  memory64 : Bool := false
  /-- Whether the symbol is a thread-local variable. -/
  threadLocal : Bool := false
  /-- Whether the output shares its memory between threads. -/
  shared : Bool := false
  /-- Whether the loader chooses the module's bases. -/
  movable : Bool := false
  deriving Repr, Inhabited

/-- Each thread has its own copy of a variable in shared memory, so only
its offset can be stored. Custom sections use the offset too, since debug
information wants it, except for memory that is not shared in an output that the
loader places: wasm-ld makes no block of thread-locals there. -/
def Request.value (q : Request) (r : Rule) : Value :=
  if r.value = .address ∧ q.threadLocal ∧ (q.shared ∨ q.custom.isSome ∧ !q.movable) then .threadOffset else r.value

/-- The number to store, before its range is checked. -/
def Request.number (q : Request) (r : Rule) : Option Int :=
  match q.found, q.custom with
  | .defined, _ => some ((q.value r).compute q.meaning q.addend)
  | _, some name => some (tombstone name q.addend)
  | .absent, none => (q.value r).absent q.meaning q.movable
  | .dropped, none => none

/-- A tombstone is no address, and only its low bits need to be stored. -/
def Request.fits (q : Request) (r : Rule) (v : Int) : Bool :=
  (q.found != .defined && q.custom.isSome) || r.fits q.memory64 v

/-- The rule and the number to store. -/
def Request.settle (q : Request) : Result (Rule × Int) := do
  let some r := rule q.kind | throw s!"unsupported relocation type {q.kind}"
  require (r.accepts q.target) s!"relocation type {q.kind} cannot name this kind of symbol"
  require (r.adds || q.addend == 0) s!"relocation type {q.kind} has no addend"
  require (r.value != .threadOffset || q.found != .defined || q.threadLocal)
    s!"relocation type {q.kind} needs a thread-local variable"
  let some v := q.number r | throw s!"relocation type {q.kind} needs a definition"
  require (q.fits r v) s!"relocation type {q.kind} is out of range: {v}"
  return (r,v)

/-- The bytes of the finished field. -/
def Request.fill (q : Request) : Result (List UInt8) := do
  let (r,v) ← q.settle
  return r.field.encode v

/-- Whether bytes that any linker wrote hold the right number. -/
def Request.check (q : Request) (bytes : List UInt8) : Bool :=
  match q.settle with
  | .ok (r,v) => decide (r.field.read bytes = some (r.field.number v))
  | .error _ => false

end WasmLink
