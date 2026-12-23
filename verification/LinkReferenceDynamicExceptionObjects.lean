import LinkReferenceDynamicLibc
import LinkReferenceDynamicCodeGroups

/-! Bind C++ or Rust exception metadata across regular objects. Check every
pointer group in its original file before selecting the first copy.
Each retained LSDA names the same winning pointer as its PC32 field. -/
namespace LinkReference.Dynamic.Exceptions
open LinkObjects Relr.Elf Relr.Elf.Objects

def Slot.inFile (i : Nat) (s : Slot) := {s with id := s.id + LinkIndex.stride * i}

def winner (slots : List Slot) (s : Slot) :=
  (slots.find? (·.reference == s.reference)).getD s

def chosen (slots : List Slot) := slots.filter fun s => winner slots s == s

def bindTypes (slots : List Slot) (r : Record) : Record :=
  {r with types := r.types.map fun t => {t with slot := winner slots t.slot}}

/-- Place all plain records first and one nonempty group per
personality in first-use order. Each size is the stream end before
the terminator, and the next group's origin. -/
def byLanguage (slots : List Slot) (records : List Record) :
    List Language → Nat → List Frames.Record → Except String (List Input)
  | [], _, _ => pure []
  | lang::langs, off, plain => do
    let [ref] := slots.filter (·.reference == lang.reference)
      | throw "missing or duplicate personality pointer"
    need (ref.target == lang.personality) "inconsistent personality reference"
    let x := grouped lang [ref] plain (records.filter (·.language == lang)) off
    return x :: (← byLanguage slots records langs x.size [])

def groupInputs (slots : List Slot) (plain : List Frames.Record) (records : List Record) :=
  byLanguage slots records (records.map Record.language).eraseDups 0 plain

end LinkReference.Dynamic.Exceptions
