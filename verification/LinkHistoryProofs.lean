import Lean
import LinkHistoryReference

namespace LinkHistoryReference
open LinkObjects LinkPlan

/-- Search for the same instruction of a live input in both files.
Neither the PCs, FDE addresses nor the physical record order need agree. -/
theorem unwind {objects : List ByteArray} {j : Job} {l r : Layout}
    {warm fresh file : ByteArray} {i id size : Nat} {a b : Base}
    (left : Unwind.Certified objects j l warm)
    (right : Unwind.Certified objects j r fresh true)
    (member : (i,file) ∈ objects.indexed) (frame : Unwind.input i file = .ok (some (id,size)))
    (live : ∃ p ∈ j.parts, p.block.id = id)
    (placed : l.find? (fun x => x.id == id) = some a)
    (moved : r.find? (fun x => x.id == id) = some b) :
    ∃ t u, Unwind.output warm = .ok t ∧ Unwind.output fresh true = .ok u ∧
      ∀ k < size,
        (∃ row, Unwind.search t.index (a.address+k) = some row ∧ row.span = ⟨a.address,size⟩) ∧
        (∃ row, Unwind.search u.index (b.address+k) = some row ∧ row.span = ⟨b.address,size⟩) := by
  obtain ⟨t,lt,first⟩ := left.lookup
  obtain ⟨u,rt,second⟩ := right.lookup
  refine ⟨t,u,lt,rt,fun k bound => ?_⟩
  rw [first,second]
  refine ⟨⟨⟨i,file,id,size,a,member,frame,live,placed,rfl⟩,?_⟩,
    ⟨⟨i,file,id,size,b,member,frame,live,moved,rfl⟩,?_⟩⟩
  all_goals simp [Unwind.Contains,bound]

end LinkHistoryReference

/-! Check the command-based comparison separately from LinkReferenceRows,
which uses Record for an input relocation. -/
run_cmd do
  for name in [``LinkHistoryReference.rejected, ``LinkHistoryReference.publication,
      ``LinkHistoryReference.reaches, ``LinkHistoryReference.promotion, ``LinkHistoryReference.unwind] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
