import LinkReferenceFold

/-! Visiting the definitions of one name in another order than the one in
which their files were loaded. A walk that swaps in a weak definition
exactly when it was loaded earlier ends with the reference's winner. -/
namespace LinkResolve.Visit
open LinkReference LinkReference.Selector

/-- Keep the definition with the smaller turn. -/
def least {α : Type} (turn : α → Nat) (old new : α) : α := if turn new < turn old then new else old

theorem least_first {α : Type} (turn : α → Nat) (rest : List α) (x : α) :
    rest.foldl (least turn) x ∈ x :: rest ∧ ∀ y ∈ x :: rest, turn (rest.foldl (least turn) x) ≤ turn y := by
  induction rest generalizing x with
  | nil => simp
  | cons z rest ih =>
    obtain ⟨mem,low⟩ := ih (least turn x z)
    rw [List.foldl_cons]
    have pick : least turn x z = x ∨ least turn x z = z := by unfold least; split <;> simp
    have bound : turn (least turn x z) ≤ turn x ∧ turn (least turn x z) ≤ turn z := by
      unfold least; split <;> omega
    refine ⟨?_,fun y hy => ?_⟩
    · rcases List.mem_cons.mp mem with h | h
      · rw [h]; rcases pick with e | e <;> simp [e]
      · simp [h]
    · have start := low _ List.mem_cons_self
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · exact low y (List.mem_cons_of_mem _ hy)

/-- What a walk over the definitions of one name ends with. -/
structure Outcome (ds : List Defn) (k : Nat) (w : Option Defn) : Prop where
  /-- One strong definition. Several can only be the same absolute value. -/
  strong : ∀ d ∈ rows (ordinaryDefs ds) k, d.weak = false → ∃ e, w = some e ∧ e ∈ rows (ordinaryDefs ds) k ∧ e.weak = false
  /-- Tentative definitions share the largest size. -/
  tentative : (∀ d ∈ rows (ordinaryDefs ds) k, d.weak = true) → requests ds k ≠ [] →
    w = some ((summary ds k).storage k)
  /-- The first weak definition. -/
  weak : (∀ d ∈ rows (ordinaryDefs ds) k, d.weak = true) → requests ds k = [] →
    w = (rows (ordinaryDefs ds) k).head?

private theorem parts (i : Input) (k : Nat) : candidates i k =
    rows (ordinaryDefs (unmasked i)) k ++ rows ((allocations (unmasked i)).map Common.defn) k := by
  simp [candidates,surviving,normalizeDefs,rows]

/-- The reference's winner is such an outcome, also if a name has two definitions. -/
theorem winner (i : Input) (k : Nat) : Outcome (unmasked i) k (LinkPlan.oracle i k) := by
  let ds := unmasked i
  have none_strong (h : ∀ d ∈ rows (ordinaryDefs ds) k, d.weak = true) :
      LinkResolve.strong (rows (ordinaryDefs ds) k) = [] := by
    rw [LinkResolve.strong,List.filter_eq_nil_iff]
    intro d m
    simp [h d m]
  have free (h : ∀ d ∈ rows (ordinaryDefs ds) k, d.weak = true) : ¬Superseded ds k := by
    rintro ⟨d,m,plain,hard,key⟩
    have := h d (by simp [rows,ordinaryDefs,m,plain,key])
    simp_all
  refine ⟨fun d m hard => ?_,fun weak some_ => ?_,fun weak none_ => ?_⟩
  · have own : d ∈ LinkResolve.strong (rows (ordinaryDefs ds) k) := List.mem_filter.mpr ⟨m,by simp [hard]⟩
    obtain ⟨e,rest,eq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem own)
    have here : e ∈ LinkResolve.strong (rows (ordinaryDefs ds) k) := by simp [eq]
    refine ⟨e,?_,(List.mem_filter.mp here).1,by simpa using (List.mem_filter.mp here).2⟩
    have split : LinkResolve.strong (candidates i k) = e :: (rest ++ LinkResolve.strong (rows ((allocations ds).map Common.defn) k)) := by
      rw [parts,LinkResolve.strong,List.filter_append]
      change LinkResolve.strong _ ++ _ = _
      rw [eq]; rfl
    simp [LinkPlan.oracle,split]
  · have pending : (summary ds k).pending := pending_iff.mpr ⟨some_,free weak⟩
    obtain ⟨c,m,key⟩ := allocation.mp pending
    have all (x) (h : x ∈ rows ((allocations ds).map Common.defn) k) : x = (summary ds k).storage k := by
      obtain ⟨m,e⟩ := List.mem_filter.mp h
      obtain ⟨c,held,rfl⟩ := List.mem_map.mp m
      have key : c.key = k := beq_iff_eq.mp e
      rw [← key]
      exact (Selector.storage held).1
    have own : c.defn ∈ rows ((allocations ds).map Common.defn) k :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem m,beq_iff_eq.mpr key⟩
    obtain ⟨e,rest,eq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem own)
    have he := all e (by simp [eq])
    have hard : e.weak = false := by rw [he]; rfl
    have split : LinkResolve.strong (candidates i k) = e :: LinkResolve.strong rest := by
      rw [parts,LinkResolve.strong,List.filter_append]
      change LinkResolve.strong _ ++ _ = _
      rw [none_strong weak,eq]
      simp [LinkResolve.strong,hard]
    simp [LinkPlan.oracle,split,he]
    rfl
  · have empty_ : rows ((allocations ds).map Common.defn) k = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro x h
      obtain ⟨m,e⟩ := List.mem_filter.mp h
      obtain ⟨c,held,rfl⟩ := List.mem_map.mp m
      have := (pending_iff.mp (allocation.mpr ⟨c,held,beq_iff_eq.mp e⟩)).1
      exact this none_
    rw [LinkPlan.oracle,parts,empty_,List.append_nil,none_strong weak]
    rfl

end LinkResolve.Visit
