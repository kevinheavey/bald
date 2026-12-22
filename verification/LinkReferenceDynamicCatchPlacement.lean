import LinkReferenceDynamicCatchProofs

/-! The descriptor count bounds the entire search when the linker
places the validated graph. No successful placement can turn a
negative catch decision into an incomplete traversal. -/
namespace LinkReference.Dynamic.Rtti
open Relr.Elf LinkObjects

variable {ds ns : List Node} {es : List Entry} {bases : LinkPlan.Layout}

private theorem placed (ok : ns.mapM (place bases) = .ok es) :
    es.length = ns.length ∧ ∀ id d, find ns id.name = some d →
      ∃ e, descriptor es id = some e ∧ e.parents = d.parents := by
  induction ns generalizing es with
  | nil =>
    simp [List.mapM_nil] at ok
    cases ok
    simp [find]
  | cons a ns ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨e,row,ok⟩ := bind_read ok
    obtain ⟨rest,tail,ok⟩ := bind_read ok
    cases ok
    obtain ⟨len,more⟩ := ih tail
    have fields : e.name = a.name ∧ e.parents = a.parents := by
      unfold place at row
      split at row <;> try contradiction
      split at row <;> cases row
      exact ⟨rfl,rfl⟩
    refine ⟨by simp [len],?_⟩
    intro id d found
    by_cases eq : a.name = id.name
    · simp [find,eq] at found
      subst d
      exact ⟨e,by simp [descriptor,fields.1,eq],fields.2⟩
    · have skipped : find ns id.name = some d := by simpa [find,eq] using found
      obtain ⟨u,h,parents⟩ := more id d skipped
      exact ⟨u,by simpa [descriptor,fields.1,eq] using h,parents⟩

private theorem completeRows {xs : List α} {f : α → Option β}
    (all : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons a xs ih =>
    obtain ⟨v,h⟩ := all a (by simp)
    obtain ⟨vs,tail⟩ := ih fun x hx => all x (List.mem_cons_of_mem _ hx)
    exact ⟨v::vs,by simp [List.mapM_cons,h,tail]⟩

theorem Tree.paths {n id names} (tree : Tree ns n id.name names)
    (ok : ns.mapM (place bases) = .ok es) : ∃ cs, Rtti.paths es n id = some cs := by
  induction n generalizing id names with
  | zero => cases tree
  | succ n ih =>
    rw [Tree] at tree
    obtain ⟨_,d,_,read,_,_,edges⟩ := tree
    obtain ⟨e,h,parents⟩ := (placed ok).2 id d read
    rw [Rtti.paths,h]
    let branch := fun (p : Nat × Base) => do
      let rest ← Rtti.paths es n (id.via p.2)
      return rest.map (Candidate.prepend e p.1 p.2)
    obtain ⟨rows,made⟩ := completeRows (xs := d.parents.indexed) (f := branch) (by
      rintro ⟨i,a⟩ edge
      obtain ⟨lt,eq⟩ := List.mem_indexed edge
      obtain ⟨sub,_,child⟩ := edges i a (by rw [List.getElem?_eq_getElem lt,eq])
      obtain ⟨cs,good⟩ := ih (id := id.via a) child
      exact ⟨cs.map (Candidate.prepend e i a),by simp [branch,good]⟩)
    change ∃ cs, (do
      let children ← e.parents.indexed.mapM branch
      return (⟨id,true,[]⟩ : Candidate) :: children.flatten) = some cs
    rw [parents,made]
    exact ⟨_,rfl⟩

theorem completeSearch {d : Node} (valid : validate ds = .ok ns) (live : d ∈ ns)
    (ok : ns.mapM (place bases) = .ok es) (name : Name) :
    ∃ result, conversion es d.name name = some result ∧
      (result.isSome ↔ ∃ c, Match es ⟨d.name,[]⟩ name c) := by
  obtain ⟨kept,_,trees⟩ := accepted valid
  have mem : d ∈ ds := by rw [kept] at live; exact (List.mem_filter.mp live).1
  obtain ⟨_,tree,_⟩ := trees d mem
  obtain ⟨cs,read⟩ := Tree.paths (id := ⟨d.name,[]⟩) tree ok
  exact ⟨selectBase cs name,by simp [conversion,(placed ok).1,read],selection_exact read⟩

end LinkReference.Dynamic.Rtti
