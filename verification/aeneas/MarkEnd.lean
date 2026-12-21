import MarkInit
import MarkQuery
import MarkPublish
import MarkRank
import MarkReplies

/-! Compose the constructor, all updates, every lookup, and finalization.
The index of every surviving function is exactly the number of live
functions before it in object and column order. -/
open Aeneas Aeneas.Std Result bitmap
namespace Wasm.Marks

theorem layout (ds : Rows) (ws : Words) (ps : List Cell)
    (shape : Shape ds.val ws.val)
    (enough : extent ds.val ≤ Usize.max) (safe : ∀ p ∈ ps, legal ds.val (point p)) :
    let old := live ds.val ws.val
    let events := flags old (ps.map point)
    let marked := unionOf old (ps.map point)
    ∃ n xs m out,
      Reachable.from_bits ds ws = ok (.Bits ds ws n) ∧ n.val = count ws.val ∧
      replay (.Bits ds ws n) ps = ok (events,.Bits ds xs m) ∧
      m.val = n.val + added events ∧ m.val = count xs.val ∧
      (∀ q, Reachable.contains (.Bits ds xs m) q = ok (marked (point q))) ∧
      Reachable.into_sorted_positions (.Bits ds xs m) = ok out ∧
      Reachable.audit_bits ds xs m = ok out ∧ alloc.vec.Vec.len out = m ∧
      (project out).Pairwise earlier ∧ (project out).Nodup ∧
      (∀ q, q ∈ project out ↔ marked q = true) ∧
      (∀ q, (project out)[rank (project out) q]? = some q ↔ marked q = true) := by
  dsimp only
  obtain ⟨n,make,size⟩ := construct ds ws ((room shape).trans enough)
  obtain ⟨xs,m,updates,valid,liveCount,delta,seen⟩ := history ds ws n ps shape size enough safe
  obtain ⟨out,result,checked,items,len⟩ := publish ds xs m valid liveCount
  refine ⟨n,xs,m,out,make,size,updates,delta,liveCount,?_,result,checked,len,?_,?_,?_,?_⟩
  · intro q
    rw [query _ _ _ _ valid,seen]
  · rw [items]
    exact sorted _ _ _
  · rw [items]
    exact once _ _
  · intro q
    rw [items,← seen]
    simpa using address ds.val xs.val 0 q.1 q.2 valid.padding
  · intro q
    rw [items,← seen]
    exact atRank valid q

#print axioms layout
end Wasm.Marks
