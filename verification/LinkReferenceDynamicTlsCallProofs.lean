import LinkReferenceDynamicTlsConsumer
import LinkReferenceDynamicGotProofs

/-! Direct and indirect resolver calls in the common TLS consumer.
The module index for private data and the tuples for imported symbols
can share both kinds of resolver entry. -/
namespace LinkReference.Dynamic.TlsUse
open Relr.Elf Relr.Dynamic.PltX86
open Relr.Dynamic.Runtime (Record)

variable {x : Image} {b : ByteArray}

theorem pltTarget (c : Certificate x b) {r : Reference} (member : r ∈ x.job.calls)
    (bias : Nat) :
    let m := x.layout.spots
    let k := x.job.jumps.idxOf r.sym
    rip (bias+nextPC m r) (number b (addr m ".text"+r.offset) 4) =
      bias+entryPC (bases m) k x.job.ibt ∧
    Record.mk (slot (bases m) k) 7 r.sym 0 true ∈ requests x := by
  obtain ⟨fit,call⟩ := c.calls.2.2 r member
  have named : r.sym ∈ x.job.jumps := List.mem_eraseDups.mpr (List.mem_map_of_mem member)
  have lt := List.idxOf_lt_length_iff.mpr named
  have pair := List.mk_mem_indexed_iff_getElem?.mpr
    (List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf lt⟩)
  exact ⟨by rw [call]; exact displacement fit bias,
    List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem pair))⟩

theorem gotTarget (c : Certificate x b) {r : Access} (member : r ∈ x.job.fixups.indirect)
    (bias : Nat) :
    let m := x.layout.spots
    let p := addr m ".text"+r.offset
    let site := x.job.fixups.target m r
    r.operand.Intact b p ∧
    rip (bias+(p+r.operand.width)) (number b p 4) = bias+site ∧
    site+8 ≤ addr m ".got"+first x.job ∧ Record.mk site 6 r.sym 0 false ∈ requests x := by
  intro m p site
  obtain ⟨op,fit,call⟩ := c.ordinary.2.1 r member
  have idx := Fixups.slot member
  have pos := List.mk_mem_indexed_iff_getElem?.mpr idx
  have lt := (List.getElem?_eq_some_iff.mp idx).1
  have rela : Rela.mk ".got" (8*x.job.fixups.slots.idxOf r.sym) 6 r.sym 0 ∈
      x.job.fixups.relas m x.job.output.packRelative :=
    List.mem_append_left _ (List.mem_map_of_mem pos)
  have rowAt := List.mem_map_of_mem (f := row m) rela
  refine ⟨op,?_,?_,?_⟩
  · rw [show number b p 4 = _ from call]
    exact displacement fit bias
  · unfold site Fixups.target first
    omega
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ rowAt))

end LinkReference.Dynamic.TlsUse
