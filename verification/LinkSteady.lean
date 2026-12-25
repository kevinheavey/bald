import RelrObjects

/-! The sections with contents of an object, and the tables that say how to link it. -/

/-- Profile hints refer to symbols by table position. They cannot change
the meaning of a link, so the model leaves them out. -/
def LinkEdit.hint (kind : Nat) := [0x6fff4c02,0x6fff4c03,0x6fff4c09].contains kind

namespace LinkReference.Edited
open Relr.Elf.Objects

/-- A section that is not a table of relocations, symbols or names, nor a hint for profiles. -/
def lasting (s : Section) : Bool :=
  s.index != 0 && !s.relocations && ![2,3,18].contains s.kind && !LinkEdit.hint s.kind

/-- A loaded section, one with SHF_LINK_ORDER or SHF_GNU_RETAIN, or a note outside any group. -/
def scanned (s : Section) : Bool := s.flags &&& 0x200082 != 0 || (s.kind == 7 && s.flags &&& 0x200 == 0)

/-- Section GC meets only sections with contents: each section whose relocations it follows is one, and so is each section that another
one describes (SHF_LINK_ORDER) or that defines a symbol. So no relocation changes a table that the linker loads. -/
def steady (f : FileInfo) : Bool :=
  (f.sections.toList.all fun s => (!scanned s || lasting s) && (s.flags &&& 0x80 == 0 || s.link == 0 || (f.sections[s.link]?).any lasting)) &&
    f.symbols.toList.all fun y => y.sect == 0 || (f.sections[y.sect]?).all lasting

variable {f : FileInfo}

theorem steady_scanned (h : steady f = true) {s : Section} (ms : s ∈ f.sections.toList) (on : scanned s = true) : lasting s = true := by
  unfold steady at h
  rw [Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.1 s ms
  simp only [on,Bool.not_true,Bool.false_or,Bool.and_eq_true] at this
  exact this.1

theorem steady_ordered (h : steady f = true) {s : Section} (ms : s ∈ f.sections.toList) (order : s.flags &&& 0x80 ≠ 0) (some_ : s.link ≠ 0) :
    ∃ o, f.sections[s.link]? = some o ∧ lasting o = true := by
  unfold steady at h
  rw [Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.1 s ms
  rw [Bool.and_eq_true] at this
  simpa [order,some_,Option.any_eq_true] using this.2

theorem steady_symbol (h : steady f = true) {y : Symbol} (my : y ∈ f.symbols.toList) (some_ : y.sect ≠ 0) {o : Section}
    (at_ : f.sections[y.sect]? = some o) : lasting o = true := by
  unfold steady at h
  rw [Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.2 y my
  simpa [some_,at_] using this

end LinkReference.Edited
