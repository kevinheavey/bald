import LinkReferenceSystemReader
import SystemLinkReaderRows
import ShortRelocProofs

/-! What the sections and processor features conditions of Means see. -/
namespace LinkReference.Equivalence
open SystemLink Relr.Elf.Objects
open SystemLink.Reader (active rows)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- The actual directory, in order. For ordinary RELA read the original
bytes. For CREL use the ordinary table at the expanded directory slot. -/
def directoryRows (b out : ByteArray) (f g : FileInfo) (n : Nat) : List SystemLink.Reloc :=
  (f.sections.toList.filter fun t => t.relocations && t.info == n).flatMap fun t => active (rows b out g t)

theorem Selected.relocations {file raw : ObjectFile} {f g : FileInfo} {out : ByteArray}
    (h : Selected file raw f) (expanded : StaticRelocations.expand file.bytes f = .ok (out,g))
    {n : Nat} {d : SystemLink.Contribution} (at_ : file.sections[n]? = some d) (live : d.alloc = true ∨ d.kind = 7) :
    d.relocs.toList = directoryRows file.bytes out f g d.index := by
  rw [h.sections] at at_
  obtain ⟨s,_,input⟩ := h.retained.reads.sections.2 n d at_
  rw [h.machine] at input
  have read := input.readRows (input.kind ▸ live)
  rw [directoryRows,input.index,← Short.tables_same]
  exact SystemLink.Reader.agreement expanded (fun _ mem => (tables_listed mem).1) read

open SystemLink.Meaning (Case Selection)

/-- At the places witnessing Means, each whole code section that Case.data
takes from a nonempty chosen file is checked with that read's bytes and
relocations. Expansion success is needed only for the row comparison. -/
theorem means_reads {disk : CoreLink.Files} {args : List String} {p : Selection} {b : ByteArray}
    (asks : AsksSystem disk args p) (required : ¬ Excused p) (means : Meaning.Means p b) :
    ∃ (extra : List Meaning.Section) (w : Meaning.Places) (image : Meaning.File),
      let c : Case := ⟨p.grown extra,w,image⟩
      p.allows extra = true ∧ Meaning.File.open b w.startup = .ok image ∧
      c.promised = some (features c.plan) ∧
      ∀ i base, (i,base) ∈ c.present → ∀ a file d,
        c.program.atoms[i]? = some a → a.data.code = true →
        p.link.source.files[a.file]? = some file → file.bytes.size ≠ 0 →
        file.sections[a.data.index]? = some d → d.size = a.data.size → d.name = a.data.name →
        Case.whole d = true → d.alloc = true →
        c.data i = d ∧ c.holds i base = true ∧
        ∃ raw f, Selected file raw f ∧ raw.sections[a.data.index]? = some d ∧
          ∀ out g, StaticRelocations.expand file.bytes f = .ok (out,g) →
            d.relocs.toList = directoryRows file.bytes out f g d.index := by
  obtain ⟨extra,w,image,allowed,opened,all⟩ := means
  let c : Case := ⟨p.grown extra,w,image⟩
  have sections : c.sections = true := all ("sections",c.sections) List.mem_cons_self
  have features_ : c.featured = true := all ("processor features",c.featured) (by
    unfold Case.conditions
    iterate 18 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
  refine ⟨extra,w,image,allowed,opened,eq_of_beq features_,?_⟩
  intro i base there a file d atom code atFile present section_ size name whole live
  obtain ⟨data,raw,f,h,original⟩ := selected_code asks required extra w image atom code atFile present section_ size name
  refine ⟨data,?_,raw,f,h,original,fun _ _ expanded => h.relocations expanded section_ (.inl live)⟩
  have ok : (!Case.whole (c.data i) || c.holds i base) = true := List.all_eq_true.mp sections (i,base) there
  change c.data i = d at data
  simpa only [data,whole,Bool.not_true,Bool.false_or] using ok

#print axioms Selected.relocations
#print axioms means_reads
end LinkReference.Equivalence
