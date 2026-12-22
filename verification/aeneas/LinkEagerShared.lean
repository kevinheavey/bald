import LinkEagerWriters
import LinkLocalShared

/-! Feed the per-file assignment from the shared placement vector to
both writers. Equality is on the completed arrays, before any reader
or relocation looks up a particular symbol number. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open LinkReference.Batch LinkReference.Defining LinkReference.Binding
open _root_.Slots
namespace LinkReference.Eager
set_option maxHeartbeats 4200000
set_option maxRecDepth 16384

variable {r : Request} {j : Job} {out : ByteArray} {fs : Slice InputFile}
    {addr : NameAddress} {ps : List NamePart} {res : NativeTable} {seed : InputFile}
    {choose : SelectorFn} {b : Slots.Base} {c : FileSymbolContext}

theorem Writes.shared (writes : Writes choose r j (layout j) out seed fs res b c)
    (tables : Tables b (forFiles j fs) fs res ps choose r j (layout j) addr c)
    (ready : prepare r = .ok j) (image : Implements j (layout j) out)
    (fits : FitsFiles j) (loaded : Loaded seed r j fs)
    (null : ∀ g, choose j (layout j) g none false = ok (.resolved Binding.nullTarget)) :
    WritesWith (LocalValue.shared c j) choose r j (layout j) out seed fs res b c := by
  obtain ⟨ms,archive,parts⟩ := writes
  refine ⟨ms,archive,?_⟩
  intro p mem
  rcases parts p mem with zero | ⟨idx,bytes,f,sec,src,data,kind,size,room,write⟩
  · exact .inl zero
  refine .inr ⟨idx,bytes,f,sec,src,data,kind,size,room,?_⟩
  have pos : (Defining.files j)[(fileId j idx).val]? = some idx :=
    (identify (index := 0) fits (active_part ready mem src) (by decide)).2.2.1
  have obj := loaded.entry _ _ _ _ _ pos archive src.1 src.2.1
  obtain ⟨_,parsed,_⟩ := src.2.2.2.2.2.2.2.1
  intro g
  obtain ⟨s,same,ids,source,full,dst,len,bytesEq,repair,fresh⟩ := write g
  have starts := LocalValue.shared_assignment tables ready image pos obj src.2.1 size
    (declarations parsed) same (null g) source.shape
  have eq : populate b.wide c (fileId j idx) s (LocalValue.shared c j idx bytes f) =
      populate b.wide c (fileId j idx) s (LocalValue.input j (layout j) idx bytes f) := by
    simp only [populate,starts]
  refine ⟨s,same,ids,source,?_,dst,len,bytesEq,repair,?_⟩
  · rw [Complete,eq]; exact full
  · simp only [table,eq]
    exact fresh

end LinkReference.Eager
