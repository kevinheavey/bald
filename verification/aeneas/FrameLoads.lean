import FrameIndexed
import FrameMap

/-! The program headers that `FrameIndexed.written` needs follow from the load plan, and from one header for the search
table. -/
open LinkReference LinkReference.Frames Relr.Mapping FrameMap
namespace FrameLoads
variable {b : ByteArray}

/-- **The headers that the reader needs.** Read-only loads `f` and `g` hold the records and the search table, and one
read-only header names the table. -/
theorem loaded (plan : Planned b) (bounded : Stripped.bounded b = true) {f g h : Program} {base size stop count : Nat} {shared : Bool}
    (sole : (loads b).filter (·.segment.kind == 0x6474e550) = [h]) (flags : h.flags = 4)
    (exact : h.segment.filesz = 12+count*8 ∧ h.segment.memsz = 12+count*8)
    (fm : f ∈ roles shared (loads b)) (fk : f.segment.kind = 1) (ff : f.flags = 4) (low : f.segment.vaddr ≤ base)
    (stream : base+size = f.segment.vaddr+f.segment.filesz) (room : 24 ≤ size)
    (gm : g ∈ roles shared (loads b)) (gk : g.segment.kind = 1) (gf : g.flags = 4) (glow : g.segment.vaddr ≤ h.segment.vaddr)
    (inside : h.segment.vaddr+(12+count*8) ≤ g.segment.vaddr+g.segment.filesz)
    (same : h.segment.offset = g.segment.offset+(h.segment.vaddr-g.segment.vaddr))
    (apart : base+(stop+4) ≤ h.segment.vaddr ∨ h.segment.vaddr+(12+count*8) ≤ base) :
    FrameIndexed.Loaded b base (f.segment.offset+(base-f.segment.vaddr)) size stop count h shared := by
  obtain ⟨f',fm,fs,fr⟩ := of_roles fm
  obtain ⟨g',gm,gs,gr⟩ := of_roles gm
  have ff : f'.flags = 4 ∨ shared = true ∧ f'.flags = 5 := fr.imp (fun e => by rw [e]; exact ff) fun e => ⟨e.1,e.2.1⟩
  have gf : g'.flags = 4 ∨ shared = true ∧ g'.flags = 5 := gr.imp (fun e => by rw [e]; exact gf) fun e => ⟨e.1,e.2.1⟩
  rw [← fs] at fk low stream ⊢
  rw [← gs] at gk glow inside same
  have fit := plan.fits f' fm fk
  simp only [well,decide_eq_true_eq] at fit
  refine ⟨bounded,accepted plan,sole,⟨_,by rw [read_only plan gm gk gf (by omega) glow inside,← same]⟩,exact,flags,?_,by omega,apart⟩
  rw [read_only plan fm fk ff (by omega) low (by omega),show f'.segment.vaddr+f'.segment.filesz-base = size by omega]

#print axioms loaded
end FrameLoads
