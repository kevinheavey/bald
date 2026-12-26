import ReaderFlags

/-! The four-section objects of crates/bald-input-parse/tests/reader_flags.rs. -/
namespace SystemLink.ReaderFlags.Examples
open Relr.Elf Relr.Elf.Objects

def suffix : UInt8 × UInt8 × Nat := (17,1,4)
def plain : UInt8 × UInt8 × Nat := (1,1,0)
def exec : UInt8 × UInt8 × Nat := (1,7,5)

def input (first second : UInt8 × UInt8 × Nat) (flags : Nat) : ByteArray :=
  let zeros := fun n => List.replicate n (0 : UInt8)
  let word := fun n : Nat => [n.toUInt8,(n/256).toUInt8,(n/65536).toUInt8,(n/16777216).toUInt8]
  let sec := fun (n,k,bits) => [n,0,0,0,k,0,0,0] ++ word bits ++ zeros 52
  ⟨Array.mk ([127,69,76,70,2,1,1] ++ zeros 9 ++ [1,0,62,0,1] ++ zeros 19 ++
    [64] ++ zeros 7 ++ word flags ++ [64] ++ zeros 5 ++ [64,0,4,0,1,0] ++
    zeros 64 ++ zeros 4 ++ [3] ++ zeros 19 ++ [64,1] ++ zeros 6 ++ [34] ++ zeros 31 ++
    sec first ++ sec second ++ [0] ++ ".note.GNU-stack".toUTF8.data.toList ++ [0] ++
    ".note.GNU-stackX".toUTF8.data.toList ++ [0])⟩

private instance (hs : List Header) : Decidable (Ordinary hs) := by
  unfold Ordinary
  infer_instance

def check (b : ByteArray) (flags : Nat) (combined first : Option Bool) : Bool :=
  match readInfoAs 8 1 b, ObjectFile.read "flags.o" b with
  | .ok f, .ok o =>
    decide (Ordinary (headers b f)) == (combined == first) &&
    o.machine == .x86 && o.flags == flags && number b 48 4 == flags &&
    (headers b f).foldl observe none == combined && note o.sections.toList == first &&
    o.execStack == first.getD false
  | _, _ => false

def casesOk (flags : Nat) : Bool :=
  check (input suffix suffix flags) flags none none &&
  check (input suffix plain flags) flags (some false) (some false) &&
  check (input exec suffix flags) flags (some true) (some true) &&
  check (input exec (1,1,4) flags) flags (some true) (some true) &&
  check (input plain exec flags) flags (some true) (some false) &&
  [(1,1,6),(1,8,4),(1,1,0x80000004)].all fun h =>
    check (input h suffix flags) flags none (some true)

#guard casesOk 0
#guard casesOk 0x812345fe

end SystemLink.ReaderFlags.Examples
