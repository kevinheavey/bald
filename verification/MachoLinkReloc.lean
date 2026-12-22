import MachoLinkRelocRecord
import MachoLinkView

/-! What each arm64 and x86-64 relocation means. `rule` gives every type
a formula, `aim` evaluates it once the linker has placed everything, and
`apply` turns the result into bytes to store or a pointer for dyld.

Letters in comments: S is the symbol, A the addend, P the field's address
and M the symbol that a SUBTRACTOR takes away. -/
namespace MachoLink.Reloc
open CoreLink

/-- The address that stands for the target. -/
inductive Reach where
  /-- S itself. -/
  | address
  /-- Where a call of S should go: S, or a stub that jumps to it. -/
  | call
  /-- A cell in the GOT that holds S. -/
  | slot
  /-- A cell that holds the address of the thread-local descriptor S. -/
  | thread
  deriving DecidableEq, Repr, Inhabited

structure Rule where
  reach : Reach
  form : Form
  /-- The instruction loads the cell only to get S. Without a cell it can
  compute S instead. -/
  load : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The table. On x86-64 the program counter is the end of the
instruction, which SIGNED_1, 2 and 4 put behind an immediate operand. -/
def rule (arch : Arch) (kind : FixupKind) : Option Rule :=
  match arch, kind.code with
  | _, 0 => some ⟨.address,.number kind.width,false⟩     -- UNSIGNED: S + A (- M)
  | .x64, 1 => some ⟨.address,.relative 4,false⟩         -- SIGNED: S + A - (P+4)
  | .x64, 2 => some ⟨.call,.relative 4,false⟩            -- BRANCH
  | .x64, 3 => some ⟨.slot,.relative 4,true⟩             -- GOT_LOAD
  | .x64, 4 => some ⟨.slot,.relative 4,false⟩            -- GOT
  | .x64, 6 => some ⟨.address,.relative 5,false⟩         -- SIGNED_1
  | .x64, 7 => some ⟨.address,.relative 6,false⟩         -- SIGNED_2
  | .x64, 8 => some ⟨.address,.relative 8,false⟩         -- SIGNED_4
  | .x64, 9 => some ⟨.thread,.relative 4,true⟩           -- TLV
  | .x64, _ => none
  | _, 2 => some ⟨.call,.branch,false⟩                   -- BRANCH26
  | _, 3 => some ⟨.address,.page,false⟩                  -- PAGE21
  | _, 4 => some ⟨.address,.low,false⟩                   -- PAGEOFF12
  | _, 5 => some ⟨.slot,.page,true⟩                      -- GOT_LOAD_PAGE21
  | _, 6 => some ⟨.slot,.low,true⟩                       -- GOT_LOAD_PAGEOFF12
  | _, 7 => some ⟨.slot,.relative 0,false⟩               -- POINTER_TO_GOT
  | _, 8 => some ⟨.thread,.page,true⟩                    -- TLVP_LOAD_PAGE21
  | _, 9 => some ⟨.thread,.low,true⟩                     -- TLVP_LOAD_PAGEOFF12
  | .arm64e, 11 => some ⟨.address,.number 8,false⟩       -- AUTHENTICATED_POINTER
  | _, _ => none

inductive Home where
  /-- An address in this image, which moves with it. -/
  | image (address : Int)
  /-- A number that is the same wherever the image is loaded. -/
  | constant (value : Int)
  /-- Another image. dyld finds it. -/
  | outside
  deriving DecidableEq, Repr, Inhabited

/-- What the linker decided about one symbol. -/
structure Resolved where
  home : Home
  /-- dyld may choose another image's definition of a weak symbol. -/
  coalesced : Bool := false
  /-- S is a thread-local variable. -/
  descriptor : Bool := false
  stub : Option Int := none
  slot : Option Int := none
  /-- The cell in `__thread_ptrs`. -/
  thread : Option Int := none
  deriving Repr, Inhabited

/-- Where everything went. -/
structure Context where
  arch : Arch
  symbol : Nat → Option Resolved
  /-- The start of an input section, in the object file. -/
  start : Nat → Int
  /-- The output address of an input address in a section. -/
  inside : Nat → Int → Option Int
  /-- The output address of an offset from a symbol, where that is not the
  symbol's address plus the offset. The linker can separate two strings
  that followed each other in the object. -/
  apart : Nat → Int → Option Int := fun _ _ => none
  /-- False for an image that is always loaded where it was linked. -/
  slides : Bool := true

/-- Where the field is. -/
structure Site where
  /-- In the output. -/
  address : Int
  /-- In the object file. -/
  source : Int
  /-- For a field of a thread-local descriptor: the start and end of the
  initial thread-local data, which descriptors state offsets into. -/
  template : Option (Int × Int) := none

/-- An address that a relocation refers to, once everything is placed. -/
inductive Aim where
  /-- Refer to this address. `direct` means that an instruction meant to
  load a cell must compute the address instead. -/
  | address (target : Int) (direct : Bool)
  /-- Store this number. -/
  | constant (value : Int)
  /-- dyld adds the addend to what the name is bound to. -/
  | bound (symbol : Nat) (addend : Int)
  deriving DecidableEq, Repr, Inhabited

/-- What x86-64 instructions and all data fields hold before linking is
part of the addend. Other arm64 instructions state theirs in an ADDEND. -/
def implicit (arch : Arch) (code : Nat) (form : Form) (stored : Nat) : Int :=
  match form with
  | .number w =>
      -- The upper half of a signed pointer says how to sign it.
      if arch = .arm64e ∧ code = 11 then (BitVec.ofNat 32 stored).toInt
      else (BitVec.ofNat (8*w) stored).toInt
  | .relative past => if arch = .x64 then (BitVec.ofNat 32 stored).toInt+(past-4) else 0
  | _ => 0

/-- The address of an offset from a symbol of this image. -/
def Context.offset (c : Context) (symbol : Nat) (address addend : Int) : Int :=
  (c.apart symbol addend).getD (address+addend)

/-- Either the cell, or S itself if nothing needs the cell. -/
def cell (r : Resolved) (c : Option Int) (load : Bool) (addend : Int) : Result Aim :=
  match c, r.home with
  | some a, _ => .ok (.address (a+addend) false)
  | none, .image a => do
      require load "the relocation needs a cell that holds the address"
      require (!r.coalesced) "a definition that dyld may replace must be loaded from a cell"
      require (addend == 0) "a load with an addend cannot compute the address"
      return .address a true
  | none, _ => .error "only an address in this image can replace a load"

/-- The position of an end of a difference. -/
def Context.place (c : Context) (t : Target) (addend : Int) : Result Int :=
  match t with
  | .section_ i =>
      match c.inside i addend with
      | some a => .ok a
      | none => .error "relocation refers to a part of a section that is not in the output"
  | .symbol i =>
      match c.symbol i with
      | none => .error "relocation names an unresolved symbol"
      | some r => do
          require (!r.descriptor) "only a thread-local relocation can name a thread-local variable"
          match r.home with
          | .image a => return c.offset i a addend
          | .constant v => return v+addend
          | .outside => throw "the difference or distance to another image is not known"

/-- S - M + A. A section-based end counts from its place in the object
file, where the assembler took the stored difference. -/
def Context.difference (c : Context) (target minus : Target) (addend : Int) : Result Int := do
  let (base,offset) := match minus with
    | .symbol _ => ((0 : Int),(0 : Int))
    | .section_ i => (c.start i,c.start i)
  let to ← c.place target (addend+base)
  let from_ ← c.place minus offset
  return to-from_

/-- Evaluate a relocation's formula. `stored` is what the field holds in
the object file. -/
def aim (c : Context) (s : Site) (f : Fixup) (stored : Nat) : Result (Rule × Aim) := do
  let some r := rule c.arch f.kind | throw s!"unknown relocation type {f.kind.code}"
  let addend := implicit c.arch f.kind.code r.form stored+f.addend
  match f.kind.minus with
  | some m =>
      require (f.kind.code == 0) "only UNSIGNED can follow a SUBTRACTOR"
      return (r,.constant (← c.difference f.target m addend))
  | none =>
  match f.target with
  | .section_ i =>
      -- The field holds an address in the object file, or the distance to it.
      let at_ ← match r.form with
        | .number _ => pure addend
        | .relative _ => pure (addend+s.source+4)
        | _ => throw "an instruction's relocation must name a symbol"
      require (r.reach == .address || r.reach == .call) "a cell must belong to a symbol"
      return (r,.address (← c.place (.section_ i) at_) false)
  | .symbol i =>
      let some d := c.symbol i | throw "relocation names an unresolved symbol"
      require (d.descriptor == (r.reach == .thread) || d.home == .outside)
        "thread-local relocations and variables must go together"
      match r.reach with
      | .slot => return (r,← cell d d.slot r.load addend)
      | .thread => return (r,← cell d d.thread r.load addend)
      | .call =>
          -- Only the start of a function has a stub.
          match d.stub, d.home with
          | some a, _ =>
              if addend = 0 then return (r,.address a false)
              else return (r,.address (← c.place f.target addend) false)
          | none, _ => return (r,.address (← c.place f.target addend) false)
      | .address =>
          match r.form, d.home with
          | .number _, .outside => return (r,.bound i addend)
          | .number _, .constant v => return (r,.constant (v+addend))
          | .number _, .image a =>
              if d.coalesced then return (r,.bound i addend)
              else return (r,.address (c.offset i a addend) false)
          | _, _ => return (r,.address (← c.place f.target addend) false)

/-- Little-endian bytes to store. -/
structure Patch where
  /-- In the same section as the fixup. -/
  offset : Nat
  width : Nat
  value : Nat
  deriving DecidableEq, Repr, Inhabited

inductive Pointee where
  | here (address : Int)
  | bound (symbol : Nat) (addend : Int)
  deriving DecidableEq, Repr, Inhabited

/-- Eight bytes that dyld must fill in. The tables that ask it to are
written elsewhere. -/
structure Pointer where
  offset : Nat
  to : Pointee
  auth : Option Auth
  deriving DecidableEq, Repr, Inhabited

inductive Output where
  | store (patches : List Patch)
  | pointer (p : Pointer)
  deriving DecidableEq, Repr, Inhabited

/-- How a signed pointer in an arm64e object asks to be signed. -/
def authOf (stored : Nat) : Auth where
  diversity := stored/2^32 % 2^16
  address := stored/2^48 % 2 == 1
  key := stored/2^49 % 4

/-- `ldr x, [x, #imm]`, the only load that a cell can be read with. -/
def isLoad (i : BitVec 32) : Bool := i &&& 0xffc00000 == 0xf9400000

/-- `ldr` becomes `add`, with the same registers and no immediate. -/
def compute (i : BitVec 32) : BitVec 32 := 0x91000000 ||| (i &&& 0x3ff)

/-- The arm64 instruction to put an address in, instead of loading a cell. -/
def prepare (form : Form) (direct : Bool) (old : Nat) : Result Nat :=
  if direct && form == .low then do
    require (isLoad (BitVec.ofNat 32 old)) "only LDR of an X register can become ADD"
    return (compute (BitVec.ofNat 32 old)).toNat
  else .ok old

/-- Store `target` in a field, replacing the load of a cell by the
computation of an address if `direct`. -/
def lower (form : Form) (direct : Bool) (old : Nat) (at_ target : Int) : Result Nat :=
  prepare form direct old >>= fun old => form.write old at_ target

/-- `movq cell(%rip), %reg` has opcode 8b and becomes `leaq` with 8d.
The byte before holds the bit for a 64-bit register, with REX and REX2. -/
def loadToLea (data : ByteArray) (offset : Nat) : Result Patch := do
  require (3 ≤ offset) "a load is cut off"
  let before ← field data (offset-3) 3
  require (before/8 % 2 == 1 && before/2^8 % 2^8 == 0x8b && before/2^16 % 2^3 == 5 &&
    before/2^22 % 4 == 0) "only MOVQ from a PC-relative address can become LEAQ"
  return ⟨offset-2,1,0x8d⟩

/-- Store a value that is now known, with the opcode it needs. -/
def store (c : Context) (s : Site) (f : Fixup) (data : ByteArray) (form : Form) (stored : Nat)
    (value : Int) (direct : Bool) : Result Output := do
  let word ← lower form direct stored s.address value
  if direct && c.arch == .x64 then
    let opcode ← loadToLea data f.offset
    return .store [opcode,⟨f.offset,form.width,word⟩]
  else return .store [⟨f.offset,form.width,word⟩]

/-- The offset that a thread-local descriptor states for an address in
the initial thread-local data. -/
def Site.within (s : Site) (address : Int) : Option Int :=
  s.template.bind fun (first,last) =>
    if first ≤ address ∧ address ≤ last then some (address-first) else none

/-- Turn an aim into bytes, or into a pointer if only dyld can know it. -/
def emit (c : Context) (s : Site) (f : Fixup) (data : ByteArray) (stored : Nat) (form : Form)
    (a : Aim) : Result Output :=
  let signed := c.arch == .arm64e && f.kind.code == 11
  let auth := if signed then some (authOf stored) else none
  match a with
  | .bound i addend => do
      require (form == .number 8) "only a 64-bit pointer can refer to another image"
      return .pointer ⟨f.offset,.bound i addend,auth⟩
  | .constant v => do
      require (!signed) "only an address can be signed"
      -- A difference has a sign. An absolute symbol need not.
      require (f.kind.minus.isNone || form == .number 8 || fits 32 v)
        "difference does not fit its field"
      store c s f data form stored v false
  | .address v direct =>
      match form with
      | .number w =>
          match s.within v with
          | some v => do
              require (!signed) "an offset cannot be signed"
              store c s f data form stored v false
          | none =>
              if c.slides || signed then do
                require (w == 8) "a 32-bit pointer cannot move with the image"
                return .pointer ⟨f.offset,.here v,auth⟩
              else store c s f data form stored v false
      | _ => store c s f data form stored v direct

/-- Whether a record of this type can have such a field and target. The
object reader keeps records as it finds them. -/
def legal (arch : Arch) (f : Fixup) : Bool :=
  match shape arch f.kind.code with
  | none => false
  | some s => f.kind.pcrel == s.pcrel && s.widths.contains f.kind.width &&
      (!s.symbol || f.target matches .symbol _)

/-- The change that a fixup makes to a section's contents. -/
def apply (c : Context) (s : Site) (f : Fixup) (data : ByteArray) : Result Output := do
  require (legal c.arch f) s!"malformed relocation of type {f.kind.code}"
  let stored ← field data f.offset f.kind.width
  let (r,a) ← aim c s f stored
  require (r.form.width == f.kind.width) "relocation has the wrong width"
  emit c s f data stored r.form a

end MachoLink.Reloc
