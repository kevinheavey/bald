import LinkArrays
import RelrObjects

/-! GNU x86-64 legacy callback lists are traversed backwards. When
publishing them as modern callback arrays, keep the ELF relocation
order and reflect each pointer's destination inside its contribution. -/
namespace LinkLegacy
open Relr.Elf Relr.Elf.Objects

def reversed (b : ByteArray) (f : FileInfo) (s : Section) :=
  s.kind == 1 && s.size > 8 && s.flags &&& 7 == 3 &&
    f.sections[sectionNames b]?.any fun strings =>
      (nameAt b strings (number b (number b 40 8 + 64*s.index) 4)).toOption.any
        fun n => (LinkArrays.legacy n).isSome

def destination (b : ByteArray) (f : FileInfo) (s : Section) (pos : Nat) :=
  let off := number b pos 8
  if number b (pos+8) 4 == 1 && reversed b f s then s.size - 8 - off else off

/-- Require one symbolic absolute pointer per slot. CRT sentinels,
literal words and externally named positions have different semantics. -/
def valid (b : ByteArray) (s : Section) (name : List Nat) (ps : List Nat)
    (labels : List Symbol) (alignment : Nat) :=
  (LinkArrays.legacy name).isSome && number b 18 2 == 62 &&
    s.kind == 1 && s.flags &&& 0x10000087 == 3 && s.size > 0 && s.size % 8 == 0 &&
    (s.stride == 0 || s.stride == 8) && alignment ≤ 8 && labels.isEmpty &&
    ps.length == s.size / 8 && ps.all (fun p =>
      number b (p+8) 4 == 1 && number b (p+12) 4 != 0) &&
    (ps.map (fun p => number b p 8)).mergeSort == (List.range (s.size / 8)).map (· * 8)

end LinkLegacy
