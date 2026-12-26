import SystemLinkNoteProofs

/-! Recover the key of a global undefined symbol in an arbitrary direct
object. Later interning of script and boundary names preserves this key. -/
namespace LinkReference.Equivalence.DriverBindOrdinary
open SystemLink

def DirectOrder (c : Choosing) : Prop :=
  c.order.toList = .script :: (List.range c.files.size).map Loaded.object

variable {c : Choosing} {r : Resolved}

private theorem more {log : List Note} (noted : Resolved.Noted c r log)
    (names : List String) :
    let t := names.foldl (fun r n => (r.intern c n id).1) r
    (∃ ns, Resolved.Noted c t ns) ∧ t.names = r.names ∧
      ∀ k m, Resolved.Has r k m → Resolved.Has t k m := by
  induction names generalizing r log with
  | nil => exact ⟨⟨_,noted⟩,rfl,fun _ _ => id⟩
  | cons n ns ih =>
    have same : (id : Global → Global) = Note.apply {name := n} := by
      funext g
      cases g
      simp [Note.apply,strict]
    obtain ⟨next,_,keep,eq⟩ := Resolved.intern_noted noted {name := n}
    simp only [Resolved.note,← same] at next keep eq
    obtain ⟨done,table,last⟩ := ih next
    exact ⟨done,table.trans eq,fun k m h => last k m (keep k m h)⟩

private theorem order (h : DirectOrder c) {i : Nat} (hi : i < c.files.size) :
    ∃ before after, c.order.toList = before ++ .object i :: after ∧
      (before.filter Loaded.isObject).length = i := by
  let xs := List.range c.files.size
  have lt : i < xs.length := by simpa [xs] using hi
  refine ⟨.script :: (xs.take i).map Loaded.object,
    (xs.drop (i+1)).map Loaded.object,?_,?_⟩
  · have split : xs = xs.take i ++ i :: xs.drop (i+1) := by
      have eq := List.take_append_drop i xs
      rw [List.drop_eq_getElem_cons lt,show xs[i] = i from List.getElem_range lt] at eq
      exact eq.symm
    change c.order.toList = .script :: xs.map Loaded.object at h
    rw [h]
    conv => lhs; rw [split,List.map_append]
    rfl
  · have all : ∀ ns : List Nat, ((ns.map Loaded.object).filter Loaded.isObject) =
        ns.map Loaded.object := by
      intro ns
      induction ns <;> simp_all [Loaded.isObject]
    change ((List.map Loaded.object (xs.take i)).filter Loaded.isObject).length = i
    rw [all,List.length_map,List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)]

theorem number (q : Request) (h : DirectOrder c) {i j : Nat}
    (hi : i < c.files.size) (pos : 0 < j) (lt : j < c.files[i]!.symbols.size)
    (bind : c.files[i]!.symbols[j]!.binding = 1)
    (undef : c.files[i]!.symbols[j]!.location = .undefined) :
    ∃ k, (q.collect c).names[i]![j]! = some k ∧
      Resolved.Has (q.collect c) k (referenceName c.files[i]!.symbols[j]!.name) := by
  obtain ⟨before,after,split,count⟩ := order h hi
  obtain ⟨noted,_,rows⟩ := Resolved.collect_noted c q.wanted
  obtain ⟨ks,here,_,_,numbered⟩ := rows before i after split
  rw [count] at here
  have row := numbered j pos (by omega)
  simp [bind,undef] at row
  obtain ⟨k,found,has⟩ := row
  obtain ⟨⟨_,one⟩,eq1,h1⟩ := more noted q.assigned
  obtain ⟨⟨_,two⟩,eq2,h2⟩ := more one (Resolved.longest _)
  obtain ⟨_,eq3,h3⟩ := more two (q.shadowed _)
  refine ⟨k,?_,h3 _ _ (h2 _ _ (h1 _ _ has))⟩
  have table : (q.collect c).names[i]? = some ks := by
    unfold Request.collect
    dsimp only
    rw [eq3,eq2,eq1,here]
  simp [getElem!_def,table,found]

#print axioms number
end LinkReference.Equivalence.DriverBindOrdinary
