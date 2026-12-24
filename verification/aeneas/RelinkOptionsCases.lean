import ElfRelink

/-! Refusals and first bytes of files that decide about a patch. -/
open Aeneas Aeneas.Std Result bald_elf_relink
namespace RelinkOptionsCases

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

/-- An input could not be proved unchanged. -/
def RelinkUnproved : Option Bool :=
  (value (bald_elf_replace_admit.Inspection.for_miss .InputProofFailed)).map Option.isSome

/-- A little-endian ELF file of this type. -/
def elf (kind : Std.U8) : Array Std.U8 18#usize :=
  Array.make 18#usize [0x7f#u8,0x45#u8,0x4c#u8,0x46#u8,2#u8,1#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,
    kind,0#u8]

/-- An object and a shared library. -/
def RelinkLibrary := [value (bald_fast_relink_probe.object_or_archive (elf 1#u8)),
  value (bald_fast_relink_probe.object_or_archive (elf 3#u8))]

end RelinkOptionsCases
