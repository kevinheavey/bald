import LinkReadyOrder

/-! A single fresh selector can use the initialized bytes as its
key. For a missing symbol take the weak bit from the first matching
writer input. A winner makes that bit immaterial. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

def nameQuery (r : Request) (j : Job) (word : Binding.Bytes) : Query :=
  let bytes := spellingOf word
  let first := (inputs r j).find? fun x => decide (x.bytes = bytes)
  (some (key bytes),(first.map Spelling.weak).getD false)

private theorem find_same {α : Type} {xs : List α} {p q : α → Bool}
    (agree : ∀ x ∈ xs, p x = q x) : xs.find? p = xs.find? q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp agree
    rw [List.find?_cons,List.find?_cons,head,ih tail]

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job}

theorem name_query (ready : prepare r = .ok j) (faith : d.Faithful n r j)
    {word : Binding.Bytes} {x : Spelling} (mem : x ∈ inputs r j)
    (matchName : d.route n x.bytes = d.route n (spellingOf word))
    (selected : spellingOf word ∈ spellings r j) :
    meaning (d.route n) r j (d.route n (spellingOf word)) = nameQuery r j word := by
  let byLabel := fun y : Spelling => decide (d.route n y.bytes = d.route n (spellingOf word))
  let byName := fun y : Spelling => decide (y.bytes = spellingOf word)
  have agree (y) (live : y ∈ inputs r j) : byLabel y = byName y := by
    obtain ⟨row,active,rfl⟩ := used ready live
    have present : row.spelling.bytes ∈ spellings r j := List.mem_map_of_mem active
    simp only [byLabel,byName,decide_eq_decide]
    exact ⟨faith.separates present selected,congrArg (d.route n)⟩
  have existsName : ∃ y, (inputs r j).find? byName = some y := by
    rw [← find_same agree]
    cases a : (inputs r j).find? byLabel with
    | none => exact False.elim (List.find?_eq_none.mp a x mem (by simp [byLabel,matchName]))
    | some y => exact ⟨y,rfl⟩
  obtain ⟨y,found⟩ := existsName
  have same : y.bytes = spellingOf word := by simpa [byName] using List.find?_some found
  have hit := (find_same agree).trans found
  simp only [byLabel] at hit
  simp only [byName] at found
  simp [meaning,nameQuery,hit,found,Spelling.query,same]

end LinkReference.Batch
