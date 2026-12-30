import WasmDataPlaced
import WasmLinkPrepareBoot

/-! `Begins.written`: an imported memory can hold anything where the module does not write, so the module writes all data, zeros too. -/
open Aeneas Aeneas.Std Result
open WasmLink.Meaning (Link Image writes)
namespace WasmDataPlaced
open WasmSegment (Entry Joined Before chunk)

/-- A write of the module covers these addresses. -/
def Covered (m : WasmLink.Module) (a b : Nat) : Prop := ∃ w ∈ writes m, w.start ≤ a ∧ b ≤ w.start+w.size

/-- **A module with fixed addresses** writes each input whose zeros may not be left out. With an imported memory, that is each input, but for shared memory. -/
theorem static_covers {m : WasmLink.Module} {es : List Entry} {os : List Output} (joined : Joined es os) {wide : Bool} {ps : List WasmData.Piece}
    (fits : ∀ p ∈ ps, WasmData.Fits wide p) (section_ : m.data = (ps.map (data wide)).toArray)
    (same : (ps.filterMap fun p => p.1.map fun a => (a.val, p.2.val)) = (os.filter (·.runtime.index.isSome)).map chunk)
    {e : Entry} (mem : e ∈ es) (all : e.2.2.2.2 = false) : Covered m e.chunk.1 e.chunk.stop := by
  obtain ⟨o, om, low, high, stored⟩ := joined.covers e mem
  refine ⟨⟨(chunk o).1, (chunk o).2.length, LinkBytes.bytes (chunk o).2⟩, ?_, low, high⟩
  unfold writes
  exact List.mem_append_right _ ((static_actives fits section_ same _).mpr
    ⟨chunk o, List.mem_map_of_mem (List.mem_filter.mpr ⟨om, Option.isSome_iff_ne_none.mpr (stored all)⟩), rfl⟩)

/-- **Shared memory** gets every output segment from the start function, with zeros if they are not stored. -/
theorem shared_covers {m : WasmLink.Module} {es : List Entry} {os : List Output} (joined : Joined es os) {pieces : List WasmLink.Meaning.Chunk}
    (all : ∀ o ∈ os, ∃ p ∈ pieces, p.address = o.runtime.address.val ∧ p.size = o.runtime.size.val)
    (fills : writes m = (pieces.map (·.store m)).reverse.map WasmLink.Meaning.Store.write) {e : Entry} (mem : e ∈ es) : Covered m e.chunk.1 e.chunk.stop := by
  obtain ⟨o, om, low, high, _⟩ := joined.covers e mem
  obtain ⟨p, pm, address, size⟩ := all o om
  refine ⟨(p.store m).write, by rw [fills]; exact List.mem_map_of_mem (List.mem_reverse.mpr (List.mem_map_of_mem pm)), ?_, ?_⟩
  · show p.address ≤ _
    rw [address]; exact low
  · show _ ≤ p.address+p.size
    rw [address, size, ← (joined.sized o om).stop]; exact high

/-- **`Begins.written`**, if each number of the image is in an input that the module writes. -/
theorem written_ok {l : Link} {m : WasmLink.Module} {im : Image}
    (there : ∀ t n x, im.at t = some n → t.file?.isSome = true → l.span? t n = some x → x.size = 0 ∨
      ∃ a b, a ≤ x.start ∧ x.start+x.size ≤ b ∧ Covered m a b) :
    ∀ t n x, im.at t = some n → t.file?.isSome = true → l.span? t n = some x →
      x.size = 0 ∨ ∃ w ∈ writes m, w.start ≤ x.start ∧ x.start+x.size ≤ w.start+w.size := by
  intro t n x at_ own span
  refine (there t n x at_ own span).imp_right ?_
  rintro ⟨a, b, low, high, w, mem, start, stop⟩
  exact ⟨w, mem, Nat.le_trans start low, Nat.le_trans high stop⟩

#print axioms static_covers
#print axioms shared_covers
#print axioms written_ok
end WasmDataPlaced
