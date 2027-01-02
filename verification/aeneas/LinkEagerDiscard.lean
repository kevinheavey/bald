import LinkEagerDirectory

/-! At address zero the translated checks can consult different
files. A section definition uses the winning file. An undefined
weak symbol uses the referring file. -/
open Aeneas Aeneas.Std Result LinkObjects Relr.Extracted.Reader
open Relr.Elf Relr.Elf.Objects LinkReference.Defining
open _root_.Slots _root_.Slots.bald_input_types
namespace LinkReference.Eager
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable {r : Request} {j : Job} {c : FileSymbolContext}
    {pos : Std.U32} {idx i : Nat} {bytes : ByteArray} {ms : List ByteArray} {f : FileInfo}
    {obj : ObjectFile} {sym : _root_.Slots.bald_elf_abi.Sym} {u : Std.Usize}

theorem Directory.checked (h : Directory r j c)
    (num : (files j)[pos.val]? = some idx) (archive : r.members = .ok ms)
    (member : (r.regular ++ ms)[idx]? = some bytes) (read : readInfoAs 8 1 bytes = .ok f)
    (inside : i < f.sections.size) :
    ∃ ps, c.layout.sections.placements.val[(Slots.index pos).val]? = some (_root_.Slots.bald_layout_placement.Placements.pack ps) ∧
      (ps.val[(Slots.index (scalar i)).val]?.any fun p => decide (p.out_sec = 0#u32)) =
        !(retained j idx i) := by
  obtain ⟨ps,slot,_,entries⟩ := h.entry _ _ _ _ _ num archive member read
  obtain ⟨p,hit,facts⟩ := entries i inside
  have small : (scalar i : Std.U32).val = i :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (inside.trans (section_count read).2))
  refine ⟨ps,?_,?_⟩
  · simpa only [Slots.index,Keys.wide] using slot
  · simp only [Slots.index,Keys.wide,small,hit]
    exact facts.flag

private theorem real (read : readInfoAs 8 1 bytes = .ok f) (nz : i ≠ 0)
    (inside : i < f.sections.size) (hit : obj.symbols.val[u.val]? = some sym)
    (field : Binding.SectionField obj.shndx_ext u.val sym.st_shndx.val i) :
    ObjectFile.impl.sym_real_section obj u = ok (some (scalar i)) := by
  have fit := inside.trans (section_count read).2
  rw [Slots.section_read hit field,Slots.sectionId,ite_eq_right (by omega)]

theorem Directory.weak (h : Directory r j c)
    (num : (files j)[pos.val]? = some idx) (archive : r.members = .ok ms)
    (member : (r.regular ++ ms)[idx]? = some bytes) (read : readInfoAs 8 1 bytes = .ok f)
    (nz : i ≠ 0) (inside : i < f.sections.size) (hit : obj.symbols.val[u.val]? = some sym)
    (field : Binding.SectionField obj.shndx_ext u.val sym.st_shndx.val i) :
    discarded_global c obj (Slots.index pos) u .WeakUndef = ok (!(retained j idx i)) := by
  obtain ⟨_,entry,flag⟩ := h.checked num archive member read inside
  rw [Slots.weak_placement (real read nz inside hit field) entry,flag]

theorem Directory.winner (h : Directory r j c) {d : InputSymbolId}
    (num : (files j)[d.file.val]? = some idx) (archive : r.members = .ok ms)
    (member : (r.regular ++ ms)[idx]? = some bytes) (read : readInfoAs 8 1 bytes = .ok f)
    (nz : i ≠ 0) (inside : i < f.sections.size)
    (object : c.files.val[(Slots.index d.file).val]? = some obj)
    (hit : obj.symbols.val[(Slots.index d.sym).val]? = some sym)
    (field : Binding.SectionField obj.shndx_ext (Slots.index d.sym).val sym.st_shndx.val i)
    (ref : ObjectFile) (file index : Std.Usize) :
    discarded_global c ref file index (.Section d) = ok (!(retained j idx i)) := by
  obtain ⟨_,entry,flag⟩ := h.checked num archive member read inside
  rw [Slots.placement object (real read nz inside hit field) entry,flag]

end LinkReference.Eager
