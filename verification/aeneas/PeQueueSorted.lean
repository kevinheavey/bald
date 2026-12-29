import PeQueue

/-! Bald offers the names of a library in the order of its index and then sorts the members that it fetches. The Lean linker goes
through the names in their order. Both come to the same. -/
namespace PeQueue
namespace State

/-- Whether an offer of the name loads its member at once. -/
def due (s : State) (id : Nat) : Bool := !s.defined id && (s.provider id).isNone && s.needed id && !s.settled id

/-- The offers that load a member at once. -/
def fetches (s : State) : List (Nat × Member) → List (Nat × Member)
  | [] => []
  | x::xs => if s.due x.1 then x :: fetches (s.offer x) xs else fetches (s.offer x) xs

theorem fetches_cons (s : State) (x : Nat × Member) (xs : List (Nat × Member)) :
    s.fetches (x::xs) = if s.due x.1 then x :: (s.offer x).fetches xs else (s.offer x).fetches xs := rfl

/-- The member that a library has for a name. -/
def first (xs : List (Nat × Member)) (id : Nat) : Option (Nat × Member) := xs.find? (·.1 = id)

theorem offer_eq (s : State) (x : Nat × Member) : s.offer x =
    {s with
      provider := fun id => if id = x.1 ∧ s.defined id = false ∧ s.provider id = none then some x.2 else s.provider id
      settled := fun id => s.settled id || (decide (id = x.1) && s.due x.1)
      queue := s.queue ++ if s.due x.1 then [.member x.2 x.1] else []} := by
  unfold offer due
  cases d : s.defined x.1 with
  | true =>
    simp only [Bool.true_or,ite_true,Bool.not_true,Bool.false_and,Bool.and_false,Bool.or_false,Bool.false_eq_true,ite_false,List.append_nil]
    have : (fun id => if id = x.1 ∧ s.defined id = false ∧ s.provider id = none then some x.2 else s.provider id) = s.provider := by
      funext id; split
      · rename_i h; obtain ⟨rfl,h,_⟩ := h; rw [d] at h; cases h
      · rfl
    rw [this]
  | false =>
    cases p : s.provider x.1 with
    | some m =>
      simp only [Option.isSome_some,Bool.or_true,ite_true,Option.isNone_some,Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_eq_true,
        ite_false,List.append_nil]
      have : (fun id => if id = x.1 ∧ s.defined id = false ∧ s.provider id = none then some x.2 else s.provider id) = s.provider := by
        funext id; split
        · rename_i h; obtain ⟨rfl,_,h⟩ := h; rw [p] at h; cases h
        · rfl
      rw [this]
    | none =>
      have same : (fun id => if id = x.1 then some x.2 else s.provider id) =
          fun id => if id = x.1 ∧ s.defined id = false ∧ s.provider id = none then some x.2 else s.provider id := by
        funext id
        by_cases e : id = x.1
        · subst e; simp [d,p]
        · simp [e]
      simp only [Option.isSome_none,Bool.or_false,Bool.false_eq_true,ite_false,Option.isNone_none,Bool.not_false,Bool.true_and,same]
      cases h : s.needed x.1 && !s.settled x.1 with
      | true =>
        simp only [ite_true,fetch,Bool.and_true]
        congr 1
        funext id
        simp only [mark]
        exact Bool.or_comm ..
      | false => simp

theorem due_offer (s : State) (x : Nat × Member) (id : Nat) : (s.offer x).due id = (s.due id && !decide (id = x.1)) := by
  rw [offer_eq]
  unfold due
  dsimp only
  by_cases e : id = x.1
  · subst e
    cases s.defined x.1 <;> cases s.provider x.1 <;> simp
  · simp [e]

/-- What reading a library does. -/
theorem offers_eq (xs : List (Nat × Member)) : ∀ s : State, xs.foldl offer s =
    {s with
      provider := fun id => if s.defined id = false ∧ s.provider id = none then (first xs id).map (·.2) else s.provider id
      settled := fun id => s.settled id || decide (id ∈ (s.fetches xs).map (·.1))
      queue := s.queue ++ (s.fetches xs).map (fun x => .member x.2 x.1)} := by
  induction xs with
  | nil =>
    intro s
    have : (fun id => if s.defined id = false ∧ s.provider id = none then (first [] id).map (·.2) else s.provider id) = s.provider := by
      funext id; split
      · rename_i h; rw [h.2]; rfl
      · rfl
    simp [fetches,this]
  | cons x xs ih =>
    intro s
    rw [List.foldl_cons,ih]
    have prov : ∀ id, (s.offer x).provider id = if id = x.1 ∧ s.defined id = false ∧ s.provider id = none then some x.2 else s.provider id := fun id => by
      rw [offer_eq]
    have defd : (s.offer x).defined = s.defined := by rw [offer_eq]
    have sett : ∀ id, (s.offer x).settled id = (s.settled id || (decide (id = x.1) && s.due x.1)) := fun id => by rw [offer_eq]
    have que : (s.offer x).queue = s.queue ++ if s.due x.1 then [.member x.2 x.1] else [] := by rw [offer_eq]
    have one : (fun id => if (s.offer x).defined id = false ∧ (s.offer x).provider id = none then (first xs id).map (·.2) else (s.offer x).provider id) =
        fun id => if s.defined id = false ∧ s.provider id = none then (first (x::xs) id).map (·.2) else s.provider id := by
      funext id
      rw [defd,prov]
      unfold first
      rw [List.find?_cons]
      by_cases e : id = x.1
      · subst e
        by_cases o : s.defined x.1 = false ∧ s.provider x.1 = none
        · simp [o]
        · simp only [o,and_false,ite_false]
      · have : ¬x.1 = id := fun h => e h.symm
        simp [e,this]
    have two : (fun id => (s.offer x).settled id || decide (id ∈ ((s.offer x).fetches xs).map (·.1))) =
        fun id => s.settled id || decide (id ∈ (s.fetches (x::xs)).map (·.1)) := by
      funext id
      rw [sett]
      rw [fetches_cons]
      cases s.due x.1 with
      | true => simp only [ite_true,Bool.and_true,List.map_cons,List.mem_cons,Bool.decide_or,Bool.or_assoc]
      | false => simp
    have three : (s.offer x).queue ++ ((s.offer x).fetches xs).map (fun x => .member x.2 x.1) = s.queue ++ (s.fetches (x::xs)).map (fun x => .member x.2 x.1) := by
      rw [que]
      rw [fetches_cons]
      cases s.due x.1 <;> simp
    rw [one,two,three]
    rw [offer_eq]

theorem fetches_sublist (xs : List (Nat × Member)) : ∀ s : State, (s.fetches xs).Sublist xs := by
  induction xs with
  | nil => exact fun _ => .refl _
  | cons x xs ih =>
    intro s
    rw [fetches_cons]
    split
    · exact (ih _).cons_cons x
    · exact (ih _).cons x

theorem fetches_mem (xs : List (Nat × Member)) : ∀ (s : State) (x : Nat × Member), x ∈ s.fetches xs ↔ s.due x.1 = true ∧ first xs x.1 = some x := by
  induction xs with
  | nil => intro s x; simp [fetches,first]
  | cons a xs ih =>
    intro s x
    have rest := ih (s.offer a) x
    rw [due_offer] at rest
    have head : first (a::xs) x.1 = if a.1 = x.1 then some a else first xs x.1 := by
      unfold first; rw [List.find?_cons]; by_cases e : a.1 = x.1 <;> simp [e]
    rw [head]
    rw [fetches_cons]
    by_cases e : a.1 = x.1
    · rw [ite_eq_left e]
      have no : x ∉ (s.offer a).fetches xs := by rw [rest]; simp [e]
      cases d : s.due a.1 with
      | true =>
        rw [ite_eq_left rfl,List.mem_cons,or_iff_left no,← e,d]
        simp [eq_comm]
      | false => rw [ite_eq_right Bool.false_ne_true,← e,d]; simp [no]
    · rw [ite_eq_right e]
      have : ¬x.1 = a.1 := fun h => e h.symm
      have ne : x ≠ a := fun h => this (by rw [h])
      have rest : x ∈ (s.offer a).fetches xs ↔ s.due x.1 = true ∧ first xs x.1 = some x := by rw [rest]; simp [this]
      split
      · rw [List.mem_cons,or_iff_right ne,rest]
      · exact rest

theorem fetches_nodup (xs : List (Nat × Member)) : ∀ s : State, ((s.fetches xs).map (·.1)).Nodup := by
  induction xs with
  | nil => simp [fetches]
  | cons a xs ih =>
    intro s
    rw [fetches_cons]
    split
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨fun m => ?_,ih _⟩
      obtain ⟨x,m,e⟩ := List.mem_map.mp m
      have := ((fetches_mem xs _ x).mp m).1
      rw [due_offer,e] at this
      simp at this
    · exact ih _

/-- **Sorting only what is fetched is enough.** `ys` has the offers of `xs` in the order of `le`, and the first offer of each name still comes
first. `fetched` is what `xs` fetches, sorted. -/
theorem offers_sorted {le : Nat → Nat → Prop} (s : State) {xs ys fetched : List (Nat × Member)}
    (antisymm : ∀ a ∈ xs, ∀ b ∈ xs, le a.1 b.1 → le b.1 a.1 → a.1 = b.1)
    (firsts : ∀ id, first ys id = first xs id) (sorted : ys.Pairwise fun a b => le a.1 b.1) (perm : fetched.Perm (s.fetches xs))
    (order : fetched.Pairwise fun a b => le a.1 b.1) :
    ys.foldl offer s = {xs.foldl offer s with queue := s.queue ++ fetched.map (fun x => .member x.2 x.1)} := by
  have members : ∀ x, x ∈ s.fetches ys ↔ x ∈ s.fetches xs := fun x => by rw [fetches_mem,fetches_mem,firsts]
  have nodup : ∀ l, (s.fetches l).Nodup := fun l => (List.pairwise_map.mp (fetches_nodup l s)).imp fun h e => h (by rw [e])
  have same : s.fetches ys = fetched := by
    have p : (s.fetches ys).Perm fetched := ((List.perm_ext_iff_of_nodup (nodup ys) (nodup xs)).mpr members).trans perm.symm
    refine p.eq_of_pairwise (le := fun a b => le a.1 b.1) (fun a b ma mb h k => ?_) (sorted.sublist (fetches_sublist ys s)) order
    have e := antisymm a ((fetches_sublist xs s).subset ((members a).mp ma)) b ((fetches_sublist xs s).subset (perm.subset mb)) h k
    have one := ((fetches_mem ys s a).mp ma).2
    have two := ((fetches_mem ys s b).mp (p.mem_iff.mpr mb)).2
    rw [e,two] at one
    exact (Option.some.inj one).symm
  have settled : ∀ id, decide (id ∈ (s.fetches ys).map (·.1)) = decide (id ∈ (s.fetches xs).map (·.1)) := fun id => by
    simp only [List.mem_map,members]
  rw [offers_eq,offers_eq xs]
  simp only [firsts,settled]
  rw [same]
#print axioms offers_sorted

end State
end PeQueue
