import LinkDelta

/-! A reusable edit for any ELF directory, including the dynamic linker.
Keep the queue so replay can count actual stores and test null edits. -/
namespace LinkDelta
open Relr Relr.Store LinkReference

theorem fields {n : Nat} {cs : List Cell} (h : Cell.Fits 0 n cs) :
    (cs.map Cell.write).Pairwise Apart ∧ Fits n (cs.map Cell.write) := by
  constructor
  · rw [List.pairwise_map]
    apply h.2.2.imp
    intro c d step
    left
    rw [stop,Cell.length]
    exact step
  intro w mem
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp mem
  refine ⟨by rw [stop,Cell.length]; exact (h.2.1 c m).2.2,?_⟩
  simpa only [Cell.write,FileHistory.word,serialize,List.append_nil] using
    validBytes c.width false [c.val]

def cells (old : ByteArray) (n : Nat) (cs : List Cell) : Option Patch := do
  guard (Cell.ready n 0 cs)
  return patch old n (cs.map Cell.write)

theorem cells_exact (old : ByteArray) (n : Nat) (cs : List Cell) :
    ((cells old n cs).bind fun p => p.run old) = Cell.pack n cs := by
  by_cases ok : Cell.ready n 0 cs
  · obtain ⟨apart,fits⟩ := fields ((Cell.ready_iff ..).mp ok)
    simpa [cells,Cell.pack,guard,ok] using patch_exact old apart fits
  · simp [cells,Cell.pack,guard,ok,failure]

end LinkDelta
