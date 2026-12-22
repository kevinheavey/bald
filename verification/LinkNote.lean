import RelrObjects

/-! Read-only ELF notes with four-byte-aligned names and descriptions.
A GNU property note has a separate ABI and must use its dedicated reader. -/
namespace LinkNote
open Relr.Elf Relr.Elf.Objects

def buildId := ".note.gnu.build-id".toList.map Char.toNat

def family (name : List Nat) :=
  name == ".note".toList.map Char.toNat ||
    (".note.".toList.map Char.toNat).isPrefixOf name

def align4 (n : Nat) := (n+3)/4*4

def desc (b : ByteArray) (p : Nat) := align4 (p+12+number b p 4)
def next (b : ByteArray) (p : Nat) := align4 (desc b p + number b (p+4) 4)

def gnu (b : ByteArray) (p : Nat) :=
  number b p 4 == 4 && number b (p+12) 4 == 0x00554e47

def record (b : ByteArray) (p stop : Nat) :=
  p+12 ≤ stop && next b p ≤ stop &&
    (number b p 4 == 0 || bytes b (p+11+number b p 4) == 0) &&
    !(gnu b p && number b (p+8) 4 == 5)

def complete (b : ByteArray) (stop : Nat) : Nat → Nat → Bool
  | 0, p => p == stop
  | n+1, p => p == stop || (record b p stop && complete b stop n (next b p))

/-- The field must fit the descriptor itself, including in later
records. The four-byte rounding belongs to the record, not the data. -/
def descriptor (b : ByteArray) (stop atPos width : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, p =>
    record b p stop &&
      ((desc b p ≤ atPos && atPos+width ≤ desc b p + number b (p+4) 4) ||
        descriptor b stop atPos width n (next b p))

def valid (b : ByteArray) (s : Section) :=
  number b 4 2 == 0x0102 && s.kind == 7 && s.flags == 2 && s.stride == 0 &&
    s.link == 0 && s.info == 0 && s.size > 0 && s.start+s.size ≤ b.size &&
    s.start%4 == 0 && number b (number b 40 8 + 64*s.index + 48) 8 == 4 &&
    complete b (s.start+s.size) (s.size/12) s.start

/-- A partial link's build ID identifies that input image. A final link
cannot publish it as the identity of a different image. -/
def previousId (b : ByteArray) (f : FileInfo) (s : Section) :=
  valid b s && gnu b s.start && number b (s.start+8) 4 == 3 &&
    number b (s.start+4) 4 > 0 && next b s.start == s.start+s.size &&
    !f.symbols.any (fun sym => sym.sect == s.index && (sym.binding != 0 || sym.kind != 3)) &&
    !f.sections.any (fun t => (t.kind == 4 || t.kind == 9) && t.info == s.index)

end LinkNote
