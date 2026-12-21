import LinkPatchShift
import LinkPatchCompared

/-! Validate one relaxed comparison and the complete resulting
patch plan. A relaxed edit uses the Boolean comparison and can only
skip the whole contribution or copy every unprotected gap. -/
namespace LinkPatch.Relax
open LinkObjects LinkObjects.Observed Relr Relr.Elf Relr.Store

structure Body where
  src : Copy
  cuts : Cuts
  extent : Nat
  tag : Nat

/-- Disable the bounded optimization for a relaxed input, regardless
of its permissions. -/
def Body.source (b : Body) : Decision.Source := ⟨reduce b.src b.cuts,true⟩

def Body.writes (b : Body) (old : ByteArray) := Decision.select (bytes old) [b.source]

def apply (old data : ByteArray) (b : Body) : ResultOf ByteArray := do
  need (admits b.src b.cuts) "invalid relaxation deletions"
  need (decide (b.extent = b.source.copy.input.length)) "wrong relaxed section extent"
  need (Parallel.prepare old.size [b.source.copy]) "invalid relaxed output"
  need (decide (b.tag = (Decision.decideFor (bytes old) b.source).tag)) "wrong relaxed comparison"
  let ws ← program data old.size
  need (decide (ws = b.writes old)) "wrong relaxed copy plan"
  let some out := ByteStore.batch old ws | throw "invalid relaxed write"
  return out

structure Verified (old data : ByteArray) (b : Body) (out : ByteArray) : Prop where
  sorted : admits b.src b.cuts
  length : b.extent = b.source.copy.input.length
  safe : Parallel.prepare old.size [b.source.copy]
  tag : b.tag = (Decision.decideFor (bytes old) b.source).tag
  stores : program data old.size = .ok (b.writes old)
  wrote : ByteStore.batch old (b.writes old) = some out

variable {old data out : ByteArray} {b : Body}

private theorem answer (b : Body) (old : ByteArray) :
    (Decision.decideFor (bytes old) b.source = .unchanged ∧ b.writes old = []) ∨
    Decision.decideFor (bytes old) b.source = .window := by
  simp only [Body.writes,Decision.select,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    Decision.decideFor]
  split
  · exact .inl ⟨rfl,rfl⟩
  · simp [Body.source]

theorem sound (ok : apply old data b = .ok out) : Verified old data b out := by
  obtain ⟨_,valid,rest⟩ := bind_read ok
  obtain ⟨_,extent,rest⟩ := bind_read rest
  obtain ⟨_,safe,rest⟩ := bind_read rest
  obtain ⟨_,choice,rest⟩ := bind_read rest
  have tag : b.tag = (Decision.decideFor (bytes old) b.source).tag :=
    of_decide_eq_true (LinkObjects.checked choice)
  obtain ⟨ws,decoded,more⟩ := bind_read rest
  obtain ⟨_,planned,more⟩ := bind_read more
  have plan : ws = b.writes old := of_decide_eq_true (LinkObjects.checked planned)
  subst ws
  cases made : ByteStore.batch old (b.writes old) with
  | none => simp [made] at more
  | some next =>
    simp only [made,pure,Except.pure,Except.ok.injEq] at more
    subst next
    exact ⟨LinkObjects.checked valid,of_decide_eq_true (LinkObjects.checked extent),
      LinkObjects.checked safe,tag,decoded,made⟩

theorem Verified.skipped (v : Verified old data b out) (zero : b.tag = 0) :
    program data old.size = .ok [] ∧ out = old := by
  have empty := ((answer b old).resolve_right (by
    intro w
    have no := v.tag
    simp [w,Decision.Choice.tag,zero] at no)).2
  have wrote := v.wrote
  rw [empty] at wrote
  exact ⟨by rw [v.stores,empty],(Option.some.inj wrote).symm⟩

theorem Verified.extent (h : Verified old data b out) :
    b.extent + (b.cuts.map fun d => d.stop-d.start).sum = b.src.input.length := by
  have cuts := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp h.sorted).1).2
  simp only [h.length,Body.source,reduce,Relax.length]
  exact size cuts

theorem Verified.producer (h : Verified old data b out) :
    out.size = old.size ∧ bytes out = queue (bytes old) (reduce b.src b.cuts).writes := by
  obtain ⟨sz,effect⟩ := ByteStore.batchExact _ _ _ h.wrote
  have same := Decision.exact_queue (bytes old) [b.source] (n := old.size) h.safe
  simp only [Decision.full,List.map_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil] at same
  exact ⟨sz,effect.trans same⟩

theorem Verified.byte (v : Verified old data b out) {i} (h : i < b.src.input.length)
    (live : protectedAt b.cuts i = false) :
    bytes out (b.src.base+(i-removed b.cuts i)) =
      if protectedAt b.src.windows i then bytes old (b.src.base+(i-removed b.cuts i))
      else b.src.input[i] := by
  rw [v.producer.2]
  exact Relax.byte v.sorted _ h live

end LinkPatch.Relax
