import LinkReferenceDynamic
import DynTlsElf
import DynSearch

/-! NOBITS contributions can span many more pages than the entire
output file. Use the decoded PT_LOAD extent, without visiting a byte
per zero or treating the section-name string table as initial data. -/
namespace LinkReference.Dynamic
open Relr.Elf Relr.Dynamic

theorem zeroAfter {src libs} (g : Lazy.Group src libs policy [])
    {a n : Nat} (tail : ZeroTail g.main a n) (calls : List Request) {i : Nat} (lt : i < n) :
    Relr.Mapping.offsetOf g.main.dir.ss (a+i) = none ∧
    Relr.Mapping.loadedByte g.main.dir.ss (bytes src.bytes) (a+i) = some 0 ∧
    (g.after g.main calls).mem (a+i) = 0 := by
  obtain ⟨⟨⟨k,s⟩,hs,load,lo,hi,_⟩,away⟩ := tail
  have mem := List.mem_iff_getElem?.mpr ⟨k,List.mk_mem_indexed_iff_getElem?.mp hs⟩
  dsimp only at load lo hi
  obtain ⟨off,zero⟩ := Relr.Mapping.bss (header_sound g.main.directoryRead).loads mem load
    (p := a+i) (by omega) (by omega) (bytes src.bytes)
  have valid := (((Lazy.group_sound g).2.2 g.main (rootInScope g)).2.2.2.2 calls).1
  refine ⟨off,zero,?_⟩
  rw [valid.outside]
  · simp [Dso.mem,memory,g.rootRead,zero]
  · intro r hr
    have h := away r hr
    omega

namespace Batch

variable {parts : List LinkObjects.Part} {g : Group}

theorem packedZero (ok : packZero parts = .ok g) :
    g.piece.label = ".bss" ∧ g.piece.content = [] ∧ g.piece.sec.kind = 8 ∧
    g.slots.map Packing.Piece.part = parts.filter LinkObjects.Part.zeroFill ∧
    g.slots.Pairwise (fun a b => a.stop ≤ b.addr) ∧
    ∀ y ∈ g.slots, y.stop ≤ g.piece.sec.size ∧
      y.addr % max 1 y.part.alignment = 0 ∧ g.piece.align % max 1 y.part.alignment = 0 := by
  unfold packZero at ok
  simp only at ok
  split at ok
  · obtain ⟨_,compat,ok⟩ := Dir.bound ok
    cases ok
    simp [need] at compat
    refine ⟨rfl,rfl,rfl,Packing.preserved ..,Packing.disjoint ..,?_⟩
    intro y hy
    obtain ⟨_,hi,aligned⟩ := Packing.aligned hy
    exact ⟨hi,aligned,compat y hy⟩
  · contradiction

end Batch

end LinkReference.Dynamic
