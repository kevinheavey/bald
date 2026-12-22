import LinkReferenceDynamicProofs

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

theorem loadedZero {j : Job} {b : ByteArray} (c : Certificate j b)
    (made : packZero parts = .ok g) (piece : g.piece ∈ j.pieces)
    {x : Packing.Piece} (mem : x ∈ g.slots) (calls : List Request) :
    let base := addr (plan j).spots g.piece.label + x.addr
    base % max 1 x.part.alignment = 0 ∧
    ∀ i < x.part.size, Relr.Mapping.offsetOf c.obj.dir.ss (base+i) = none ∧
      Relr.Mapping.loadedByte c.obj.dir.ss (bytes b) (base+i) = some 0 ∧
      (c.group.after c.obj calls).mem (base+i) = 0 := by
  obtain ⟨name,_,_,_,_,slots⟩ := packedZero made
  obtain ⟨bound,aligned,div⟩ := slots x mem
  obtain ⟨s,_,pos,al,_,_,zero⟩ := c.covered g.piece piece
  rw [pos] at al zero
  have base := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero div) (Nat.dvd_of_mod_eq_zero al)
  refine ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_add base (Nat.dvd_of_mod_eq_zero aligned)),?_⟩
  intro i lt
  rw [Nat.add_assoc]
  exact zeroAfter c.group (zero name) calls (Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt _) bound)

end Batch
end LinkReference.Dynamic
