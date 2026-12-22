import CoreLinkCodec
import MachoLinkView

/-! Bounded reads of the encodings that Mach-O tables use. Every reader
takes the position where its table ends. -/
namespace MachoLink.Image
open CoreLink

/-- The byte at a position before `stop`. -/
def byte (b : ByteArray) (stop p : Nat) : Result Nat :=
  if p < stop ∧ p < b.size then .ok (b.get! p).toNat else .error s!"truncated table at {p}"

/-- The bytes up to a NUL, and the position after it. -/
def string (b : ByteArray) (stop p : Nat) : Result (List UInt8 × Nat) :=
  go (stop-p) p []
where
  go : Nat → Nat → List UInt8 → Result (List UInt8 × Nat)
    | 0, p, _ => .error s!"unterminated name at {p}"
    | n+1, p, out =>
      if p < b.size then
        let c := b.get! p
        if c == 0 then .ok (out.reverse,p+1) else go n (p+1) (c :: out)
      else .error s!"truncated name at {p}"

/-- One character for each byte, as `CoreLink.spell` does. -/
def letters (cs : List UInt8) : String := ofLetters (cs.map UInt8.toNat)

def name (b : ByteArray) (stop p : Nat) : Result String := do return letters (← string b stop p).1

/-- ULEB128, which must fit in 64 bits. -/
def uleb (b : ByteArray) (stop p : Nat) : Result (Nat × Nat) := (getUnsigned 64).within stop b p

/-- SLEB128, likewise. -/
def sleb (b : ByteArray) (stop p : Nat) : Result (Int × Nat) := (getSigned 64).within stop b p

/-- `n` bits of a word from bit `low`. -/
def bits (word low n : Nat) : Nat := (word >>> low) % 2^n

def bit (word n : Nat) : Bool := bits word n 1 == 1

end MachoLink.Image

namespace MachoLink
open CoreLink

/-- The virtual memory page of the system, which segments start on. -/
def Arch.page : Arch → Nat
  | .x64 => 0x1000
  | .arm64 | .arm64e => 0x4000

/-- S_*, without the attributes. -/
def OutputSection.type (s : OutputSection) : Nat := s.flags % 256

/-- S_ZEROFILL, S_GB_ZEROFILL and S_THREAD_LOCAL_ZEROFILL. -/
def OutputSection.zero (s : OutputSection) : Bool := s.type ∈ [1,0xc,0x12]

/-- S_ATTR_PURE_INSTRUCTIONS or S_ATTR_SOME_INSTRUCTIONS. -/
def OutputSection.code (s : OutputSection) : Bool := Image.bit s.flags 31 || Image.bit s.flags 10

namespace View

/-- The file position of `n` stored bytes at an address. -/
def position (v : View) (address n : Nat) : Option Nat :=
  v.segments.toList.findSome? fun s => s.region.position address n

/-- The address of the Mach header, which offsets in the file count from. -/
def base (v : View) : Nat :=
  ((v.segments.find? fun s => s.region.offset == 0 && s.region.stored != 0).map (·.region.address)).getD 0

end View
end MachoLink
