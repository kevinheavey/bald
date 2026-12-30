import LinkReferenceMalformed

/-! Objects that Bald refuses in LLD mode. It follows LLD, which is stricter than GNU ld about some tables. -/
namespace LinkReference.Equivalence
open Relr.Elf Relr.Elf.Objects

/-- A reason for Bald to refuse an object, in LLD mode if `lld` is set. LLD mode has all reasons of GNU mode here, although
it reads some of those objects, such as those with REL tables. -/
inductive Refusal (lld : Bool) (b : ByteArray) (f : FileInfo) : Prop
  | malformed : Malformed b f → Refusal lld b f
  /-- GNU ld rounds such an alignment down. -/
  | alignment {s} : lld = true → s ∈ f.sections → (∀ n < 32, headerField b s 48 8 ≠ 2^n) → headerField b s 48 8 ≠ 0 → Refusal lld b f
  /-- The specification has no such binding. -/
  | binding {s} : lld = true → s ∈ f.symbols → 3 ≤ s.binding → s.binding < 10 → Refusal lld b f
  /-- The value of a tentative definition is its alignment. -/
  | common {s} : lld = true → s ∈ f.symbols → s.sect = LinkIndex.inputCommon → (∀ n < 32, s.value ≠ 2^n) → Refusal lld b f
  /-- Versions of symbols in a file without symbols. -/
  | versions {s} : lld = true → s ∈ f.sections → f.table = 0 → s.kind = 0x6fffffff → Refusal lld b f
  /-- LLD reads a group as a list of words that starts with 0 or 1. -/
  | group {g} : lld = true → g ∈ f.sections → g.kind = 17 →
      g.stride ≠ 4 ∨ g.size % 4 ≠ 0 ∨ g.size = 0 ∨ 1 < number b g.start 4 → Refusal lld b f

/-- GNU mode refuses only malformed objects. -/
theorem refused_gnu {b f} : Refusal false b f ↔ Malformed b f :=
  ⟨fun h => by cases h <;> first | assumption | contradiction,.malformed⟩

end LinkReference.Equivalence
