import LinkReferenceDynamicLsda

/-! Decode GCC, Clang and rustc exception frames. The personality is indirect,
and the language-specific data areas (LSDAs) use function-relative call
sites. Preserve the actions and track the type fields needing relocation. -/
namespace LinkReference.Dynamic
namespace Exceptions
open LinkObjects Relr.Elf Relr.Elf.Objects

structure Record where
  language : Language
  off : Nat
  frame : Frames.Record
  table : Nat
  addend : Nat
  payload : List Nat
  types : List Handler

structure Input where
  language : Language
  slots : List Slot
  size : Nat
  plain : List Frames.Record
  origin : Nat
  records : List Record

/-- Canonical output places all zR records first, then one group per
personality. The offsets refer to the newly placed FDEs. -/
def recordBytes (r : Record) := 21+r.frame.instructions.length

def position : Nat → List Record → List Record
  | _, [] => []
  | p, r::rs => {r with off := p} :: position (p + recordBytes r) rs

def ordinarySize (plain : List Frames.Record) :=
  if plain.isEmpty then 0 else 24+(plain.map fun r => 16+r.instructions.length).sum

def grouped (lang : Language) (slots : List Slot)
    (plain : List Frames.Record) (rs : List Record) (start := 0) : Input :=
  let origin := start+ordinarySize plain
  ⟨lang,slots,origin+32+(rs.map recordBytes).sum,plain,origin,position (origin+32) rs⟩

end Exceptions

end LinkReference.Dynamic
