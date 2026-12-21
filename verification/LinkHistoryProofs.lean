import Lean
import LinkHistoryDelta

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

namespace LinkDelta
open LinkReference

-- Moved two-byte field, old nonempty padding, and a retained byte.
private def input := [1,2,0,0,7,0,9,8].toByteArray
private def moved := patch input 7 [⟨4,[7]⟩,⟨2,[1,2]⟩]

#guard moved.writes.map Relr.Store.Write.offset == [2,6,1,0]
#guard (moved.run input).map ByteArray.data == some #[0,0,1,2,7,0,0]
#guard (patch input 10 [⟨0,[1,2]⟩,⟨4,[7]⟩,⟨6,[9,8]⟩]).writes.isEmpty
#guard (cells input 2 [⟨0,2,513⟩]).any (·.writes.isEmpty)
#guard (cells input 4 [⟨0,2,513⟩,⟨1,1,1⟩]).isNone
#guard (cells input 4 [⟨3,2,0⟩]).isNone

end LinkDelta

/-! Check the command-based comparison separately from LinkReferenceRows,
which uses Record for an input relocation. -/
run_cmd do
  for name in [``LinkDelta.patch_exact, ``LinkDelta.patch_null, ``LinkDelta.cells_exact,
      ``LinkDelta.Static.published, ``LinkDelta.Static.edits, ``LinkDelta.history, ``LinkDelta.append,
      ``LinkDelta.success, ``LinkDelta.refusal, ``LinkDelta.failures,
      ``LinkHistoryReference.commands, ``LinkHistoryReference.retry,
      ``LinkHistoryReference.rejected, ``LinkHistoryReference.publication,
      ``LinkHistoryReference.reaches, ``LinkHistoryReference.promotion, ``LinkHistoryReference.unwind] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
