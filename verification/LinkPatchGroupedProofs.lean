import LinkPatchGrouped

/-! Drop the reservation only after matching the whole packet to
the forecast. Each selective slice is represented in the flat replay
as one raw copy with no protected intervals of its own. -/
namespace LinkPatch.Grouped
open Relr Relr.Store Relr.Elf LinkObjects Partition

structure Capture where
  headers : List Header
  data : ByteArray

def capture (n : Nat) (xs : List Mixed.Operation) : Capture :=
  let ps := xs.map pack
  ⟨ps.map Packet.header,Queue.encode n (ps.flatMap Packet.copies)⟩

def read (n : Nat) (c : Capture) : Except String (List Packet) := do
  let cs ← readPlan c.data n
  let some ps := assemble c.headers cs | throw "invalid operation grouping"
  return ps

theorem flat {n c ps} (ok : read n c = .ok ps) :
    ps.map Packet.header = c.headers ∧ readPlan c.data n = .ok (ps.flatMap Packet.copies) := by
  obtain ⟨cs,read,ok⟩ := bind_read ok
  cases k : assemble c.headers cs with
  | none => simp [k,throw] at ok
  | some xs =>
    simp only [k] at ok
    cases ok
    have h := joined k
    rw [h.2]
    exact ⟨h.1,read⟩

def verify (n : Nat) (ops : List Mixed.Operation) (predicted : Capture) : Except String Unit := do
  let ps ← read n predicted
  need (same ps (ops.map pack)) "incorrect grouped forecast"

private theorem plain {old : File} {cs : List Write} {w : Write}
    (mem : w ∈ LinkDelta.changed old cs) : (raw w).writes = [w] := by
  have positive : 0 < w.bytes.length := by
    have different := (List.mem_filter.mp mem).2
    cases h : w.bytes with
    | nil => simp [h,Relr.Store.read] at different
    | cons => simp
  simp [raw,Copy.writes,copies,gap,positive]

theorem expands {old : File} {bs : List Selection.Body} {ops : List Mixed.Operation}
    (offered : ∀ op ∈ ops, op ∈ Mixed.program old bs) :
    ((ops.map pack).flatMap Packet.copies).flatMap Copy.writes = Mixed.writes ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    obtain ⟨h,rest⟩ := List.forall_mem_cons.mp offered
    have head : (pack op).copies.flatMap Copy.writes = op.writes := by
      cases g : op.gaps with
      | none => simp [pack,g,Mixed.Operation.writes]
      | some ws =>
        have fromGaps := (Mixed.bounded op h ws g).2.2
        simp only [pack,g,Mixed.Operation.writes,Option.getD_some,List.flatMap_def,List.map_map]
        suffices eq : ws.map (Copy.writes ∘ raw) = ws.map (fun w => [w]) by
          rw [eq,← List.flatMap_def,List.flatMap_singleton']
        apply List.map_congr_left
        intro w mem
        rw [fromGaps] at mem
        exact plain mem
    rw [List.map_cons,List.flatMap_cons,List.flatMap_append,head,ih rest]
    rfl

theorem matched {n ops predicted seen ps}
    (issued : verify n ops predicted = .ok ())
    (loaded : read n predicted = .ok seen)
    (matched : same ps seen) :
    ∃ xs : List Mixed.Operation, xs.Perm ops ∧ ps = xs.map pack := by
  obtain ⟨qs,read,ok⟩ := bind_read issued
  cases Except.ok.inj (read.symm.trans loaded)
  exact lift ((permutation matched).trans (permutation (LinkObjects.checked ok))) rfl

theorem applied {old out : ByteArray} {before now : List ByteArray} {p : Predict.Prediction}
    {hashed : Bool} {ops : List Mixed.Operation} {data : ByteArray}
    (made : Predict.predict old before now hashed = .ok p)
    (perm : ops.Perm (Mixed.forecast old p))
    (read : readPlan data old.size = .ok ((ops.map pack).flatMap Packet.copies))
    (ran : Parallel.run old data = .ok out) : out = p.out := by
  obtain ⟨cs,accepted⟩ := Parallel.sound ran
  have wrote := accepted.wrote
  rw [Except.ok.inj (accepted.read.symm.trans read),
    expands (bs := p.edits) (old := bytes old) (fun _ h => perm.mem_iff.mp h)] at wrote
  exact Option.some.inj (wrote.symm.trans (Mixed.scheduled made perm).2.2.2.1)

end LinkPatch.Grouped
