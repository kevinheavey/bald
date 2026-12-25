import RelrObjects

/-! The sections with contents of an object. Relocations change these, never a table that says how to link the object. -/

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

/-- No relocation changes such a table, if it has flags for which section GC follows its relocations. -/
def steady (f : FileInfo) : Bool :=
  f.sections.toList.all fun q => !q.relocations || (f.sections[q.info]?).all fun s => s.index != q.info || !scanned s || lasting s

theorem steady_sound {f : FileInfo} (h : steady f = true) {q s : Section} (mq : q ∈ f.sections.toList) (rel : q.relocations = true)
    (at_ : f.sections[q.info]? = some s) (index : s.index = q.info) (on : scanned s = true) : lasting s = true := by
  have := List.all_eq_true.mp h q mq
  simpa [rel,at_,index,on] using this

end LinkReference.Edited
