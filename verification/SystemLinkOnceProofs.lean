import SystemLinkSelectProofs

/-! In a link of the Lean linker, each object has one place in the order of loading. -/
namespace SystemLink
open CoreLink (bind_ok require_ok)
open CoreLink.Search (Visits)
namespace Choosing

/-- An object that is in the order of loading has one place there, and a number that a later one can't get. The mode of the link is `lld`. -/
structure Once (lld : Bool) (c : Choosing) : Prop where
  once : ∀ (i j f : Nat), c.order[i]? = some (Loaded.object f) → c.order[j]? = some (Loaded.object f) → i = j
  known : ∀ (i f : Nat), c.order[i]? = some (Loaded.object f) → f < c.files.size
  mode : c.strictest = lld

variable {q : Request} {lld : Bool} {c d : Choosing}

theorem Once.load {x : Candidate} (h : Once lld c) (ok : c.load x = .ok d) : Once lld d := by
  have at_push {xs : Array Loaded} {x y : Loaded} {i : Nat} (at_ : (xs.push x)[i]? = some y) : xs[i]? = some y ∨ i = xs.size ∧ x = y := by
    rw [Array.getElem?_push] at at_
    split at at_
    · next e => exact .inr ⟨e,Option.some.inj at_⟩
    · exact .inl at_
  cases x with
  | object file always summary =>
    dsimp only [Choosing.load,split_exact,release_exact] at ok
    simp only [bind_ok,require_ok,pure,Except.pure,Except.ok.injEq] at ok
    obtain ⟨_,_,tidy,_,flags,_,t,_,rfl⟩ := ok
    refine ⟨fun i j f hi hj => ?_,fun i f hi => ?_,h.mode⟩
    · rcases at_push hi with hi | ⟨ei,ef⟩ <;> rcases at_push hj with hj | ⟨ej,eg⟩
      · exact h.once i j f hi hj
      · cases eg; exact absurd (h.known i _ hi) (Nat.lt_irrefl _)
      · cases ef; exact absurd (h.known j _ hj) (Nat.lt_irrefl _)
      · exact ei.trans ej.symm
    · simp only [Array.size_push]
      rcases at_push hi with hi | ⟨_,ef⟩
      · have := h.known i f hi; omega
      · cases ef; omega
  | shared lib always summary =>
    simp only [Choosing.load,split_exact,bind_ok,require_ok,pure,Except.pure,Except.ok.injEq] at ok
    obtain ⟨_,_,t,_,rfl⟩ := ok
    have old {i f : Nat} (hi : (c.order.push (Loaded.shared c.libraries.size))[i]? = some (Loaded.object f)) : c.order[i]? = some (Loaded.object f) :=
      (at_push hi).resolve_right fun e => by cases e.2
    exact ⟨fun i j f hi hj => h.once i j f (old hi) (old hj),fun i f hi => h.known i f (old hi),h.mode⟩

theorem Once.visits {vs : List (Candidate × Bool)} (h : Once lld c) (v : Visits search c vs d) : Once lld d := by
  induction v with
  | done => exact h
  | take _ loaded _ ih => exact ih (h.load loaded)
  | skip _ _ ih => exact ih h

theorem Once.ask {name : String} (h : Once lld c) (a : q.Asks c name d) : Once lld d := by
  cases a with
  | known => exact h
  | new => exact ⟨h.once,h.known,h.mode⟩

theorem Once.round {inputs : List Input} {left : List (List Candidate)} (h : Once lld c) (r : q.Round c inputs d left) : Once lld d := by
  induction r with
  | done => exact h
  | ask _ asks _ ih => exact ih (h.ask asks)
  | search _ once _ ih =>
    obtain ⟨_,visits,_⟩ := once.looks
    exact ih (h.visits visits)

theorem Once.walks {inputs : List Input} (h : Once lld c) (w : q.Walks c inputs d) : Once lld d := by
  induction w with
  | done => exact h
  | ask _ asks _ ih => exact ih (h.ask asks)
  | search _ enters settled _ ih =>
    obtain ⟨_,visits,_⟩ := settled.looks
    cases enters with
    | plain => exact ih (h.visits visits)
    | group _ first => exact ih ((h.round first).visits visits)

/-- To number the libraries in another order leaves the objects alone. -/
theorem Once.arrange (h : Once lld c) : Once lld c.arrange := by
  unfold Choosing.arrange
  split
  · exact h
  have old {i f : Nat} {g : Nat → Nat} (hi : (c.order.map fun | Loaded.shared k => Loaded.shared (g k) | l => l)[i]? = some (Loaded.object f)) :
      c.order[i]? = some (Loaded.object f) := by
    rw [Array.getElem?_map,Option.map_eq_some_iff] at hi
    obtain ⟨l,at_,eq⟩ := hi
    cases l <;> cases eq
    exact at_
  exact ⟨fun i j f hi hj => h.once i j f (old hi) (old hj),fun i f hi => h.known i f (old hi),h.mode⟩
end Choosing

/-- At the start there is no object. -/
theorem Request.begin_once {q : Request} {c : Choosing} (ok : q.begin_ = .ok c) : c.Once q.lld := by
  simp only [begin_,bind_ok,pure,Except.pure,Except.ok.injEq] at ok
  obtain ⟨_,_,rfl⟩ := ok
  have none_ {i f : Nat} (hi : (#[Loaded.script] : Array Loaded)[i]? = some (Loaded.object f)) : False := by
    cases i with
    | zero => cases hi
    | succ i => simp at hi
  exact ⟨fun _ _ _ hi _ => (none_ hi).elim,fun _ _ hi => (none_ hi).elim,rfl⟩

/-- **Every link loads each object once**, in the mode that the command asks for. -/
theorem Request.choose_once {q : Request} {inputs : List Input} {c : Choosing} (ok : q.choose inputs = .ok c) : c.Once q.lld := by
  simp only [Request.choose,bind_ok] at ok
  obtain ⟨b,start,t,_,d,ran,u,_,eq⟩ := ok
  cases eq
  have first := begin_once start
  have last := Choosing.Once.walks (c := {b with table := t}) ⟨first.once,first.known,first.mode⟩ (Request.walk_iff.mp ran)
  exact Choosing.Once.arrange ⟨last.once,last.known,last.mode⟩

#print axioms Request.choose_once
end SystemLink
