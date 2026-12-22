import RelrNumber

/-! What the linkers for every format share. Nothing here may mention a
format. The `PeLink`, `WasmLink` and `MachoLink` modules import this and
never each other. `scripts/check-lean-formats.py` enforces both rules. -/
namespace CoreLink

abbrev Result := Except String

def require (test : Bool) (reason : String) : Result Unit :=
  if test then .ok () else .error reason

/-- Name the file that an error is about. -/
def label (path : String) (r : Result α) : Result α :=
  r.mapError fun e => s!"{path}: {e}"

/-- A little-endian number of `n` bytes, which must all exist. -/
def field (b : ByteArray) (p n : Nat) : Result Nat :=
  if p+n ≤ b.size then .ok (Relr.Elf.number b p n)
  else .error s!"truncated field at {p}"

/-- Exactly `n` bytes from position `p`. -/
def slice (b : ByteArray) (p n : Nat) : Result ByteArray :=
  if p+n ≤ b.size then .ok (b.extract p (p+n))
  else .error s!"truncated data at {p}"

/-- Two's complement reading of an `n`-byte number. -/
def signed (n value : Nat) : Int :=
  if value < 2^(8*n-1) then value else (value : Int)-2^(8*n)

/-- Names are byte strings. Each byte becomes the character with that
code, so different spellings are always different strings. -/
def spell (b : ByteArray) : String := String.ofList (b.toList.map fun c => Char.ofNat c.toNat)

/-- The bytes from `p` up to the first NUL, or `limit` bytes without one.
The end of the file also ends the name. -/
def text (b : ByteArray) (p limit : Nat) : String :=
  let stop := min b.size (p+limit)
  spell (b.extract p (((List.range' p (stop-p)).find? fun i => b.get! i == 0).getD stop))

/-- A field to fill in. `κ` says how to compute and encode the value and
`τ` names what it refers to. Both belong to the format. -/
structure Fixup (κ τ : Type) where
  /-- From the start of the contents that hold the field. -/
  offset : Nat
  kind : κ
  target : τ
  /-- Only what the relocation record states. An addend stored in the
  field stays there, and the relocation formula reads it. -/
  addend : Int := 0
  deriving Repr, Inhabited, DecidableEq

/-- A file inside an archive. -/
structure Member where
  name : String
  /-- Position of the member's header, which its index entries give. -/
  offset : Nat
  data : ByteArray
  deriving Inhabited

/-- A name that a file defines. `δ` is what the format compares when two
files define it. -/
structure Offer (δ : Type) where
  name : String
  /-- The defining row in the file's symbol table. -/
  symbol : Nat
  claim : δ
  deriving Repr, Inhabited

/-- A name that a file needs from elsewhere. -/
structure Demand where
  name : String
  symbol : Nat
  /-- Whether an archive member may be loaded to supply it. -/
  pulls : Bool
  /-- Whether the link fails if nothing supplies it. -/
  strict : Bool
  deriving Repr, Inhabited, DecidableEq

/-- All that symbol resolution sees of one input. -/
structure Summary (δ : Type) where
  path : String
  offers : Array (Offer δ)
  demands : Array Demand
  deriving Inhabited

/-- How a format chooses between two definitions of a name. The first
argument is the name and the second the current choice. The result says
whether the newcomer replaces it, and the claim that then stands. An
error reports a conflict. -/
abbrev Join (δ : Type) := String → δ → δ → Result (Bool × δ)

/-- A range of loaded memory and the part of the file that fills it.
Memory beyond `stored` is zero. -/
structure Region where
  name : String
  address : Nat
  size : Nat
  offset : Nat
  stored : Nat
  read : Bool
  write : Bool
  execute : Bool
  deriving Repr, Inhabited, DecidableEq

/-- The file position of `n` stored bytes at an address. -/
def Region.position (r : Region) (address n : Nat) : Option Nat :=
  if r.address ≤ address ∧ address+n ≤ r.address+min r.size r.stored then
    some (r.offset+(address-r.address)) else none

end CoreLink
