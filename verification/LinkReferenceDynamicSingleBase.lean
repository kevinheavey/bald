import LinkReferenceDynamicCatch

namespace LinkReference.Dynamic.Rtti

/-- A single public edge does not change whether an ancestor can be
caught. In particular, multiple paths inside its base retain their
original subobject identities and access rights. -/
private theorem publicEdge (d : Entry) (a : Base) (publicEdge : a.isPublic = true)
    (cs : List Candidate) (name : Name) :
    selectBase (cs.map (Candidate.prepend d 0 a)) name =
      (selectBase cs name).map (Candidate.prepend d 0 a) := by
  let f := Candidate.prepend d 0 a
  have filt : (cs.map f).filter (·.target.name == name) =
      (cs.filter (·.target.name == name)).map f := by rw [List.filter_map]; rfl
  change selectBase (cs.map f) name = _
  dsimp only [selectBase]
  rw [filt,List.find?_map]
  generalize cs.filter (·.target.name == name) = xs
  have same : Candidate.visible ∘ f = Candidate.visible := by
    funext x
    simp [f,Candidate.prepend,publicEdge]
  rw [same]
  cases h : xs.find? Candidate.visible with
  | none => rfl
  | some x =>
    simp [List.all_map,Function.comp_def,f,Candidate.prepend,guard]

theorem singleBase {ds : List Entry} {d : Entry} {id : BaseId} {a : Base}
    {name : Name} {n : Nat} {cs : List Candidate}
    (found : descriptor ds id = some d) (only : d.parents = [a])
    (pub : a.isPublic = true) (other : id.name ≠ name)
    (child : paths ds n (id.via a) = some cs) :
    (paths ds (n+1) id).map (fun xs => selectBase xs name) =
      some ((selectBase cs name).map (Candidate.prepend d 0 a)) := by
  have visit : paths ds (n+1) id =
      some (⟨id,true,[]⟩ :: cs.map (Candidate.prepend d 0 a)) := by
    rw [paths,found]
    simp [only,show [a].indexed = [(0,a)] from rfl,List.mapM_cons,child]
  rw [visit,Option.map_some,← publicEdge d a pub]
  simp [selectBase,other]

end LinkReference.Dynamic.Rtti
