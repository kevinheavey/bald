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
  /-- The first strong definition. Without --allow-multiple-definition, several can only be the same absolute value. -/
  strong : ∀ d, (LinkResolve.strong (rows (ordinaryDefs ds) k)).head? = some d → w = some d
  /-- Tentative definitions share the largest size. -/
  tentative : (∀ d ∈ rows (ordinaryDefs ds) k, d.weak = true) → requests ds k ≠ [] →
    w = some ((summary ds k).storage k)
  /-- The first weak definition. -/
  weak : (∀ d ∈ rows (ordinaryDefs ds) k, d.weak = true) → requests ds k = [] →
    w = (rows (ordinaryDefs ds) k).head?

/-- The winner of a name among some definitions. -/
def winnerOf (ds : List Defn) (k : Nat) : Option Defn :=
  let cs := rows (normalizeDefs ds) k
  (LinkResolve.strong cs).head?.or cs.head?

theorem oracle_of (i : Input) (k : Nat) : LinkPlan.oracle i k = winnerOf (unmasked i) k := rfl

private theorem parts (ds : List Defn) (k : Nat) : rows (normalizeDefs ds) k =
    rows (ordinaryDefs ds) k ++ rows ((allocations ds).map Common.defn) k := by
  simp [normalizeDefs,rows]

/-- The winner is such an outcome, also if a name has two definitions. -/
theorem winner (ds : List Defn) (k : Nat) : Outcome ds k (winnerOf ds k) := by
  have none_strong (h : ∀ d ∈ rows (ordinaryDefs ds) k, d.weak = true) :
      LinkResolve.strong (rows (ordinaryDefs ds) k) = [] := by
    rw [LinkResolve.strong,List.filter_eq_nil_iff]
    intro d m
    simp [h d m]
  have free (h : ∀ d ∈ rows (ordinaryDefs ds) k, d.weak = true) : ¬Superseded ds k := by
    rintro ⟨d,m,plain,hard,key⟩
    have := h d (by simp [rows,ordinaryDefs,m,plain,key])
    simp_all
  refine ⟨fun e first => ?_,fun weak some_ => ?_,fun weak none_ => ?_⟩
  · obtain ⟨rest,eq⟩ := List.head?_eq_some_iff.mp first
    have split : LinkResolve.strong (rows (normalizeDefs ds) k) = e :: (rest ++ LinkResolve.strong (rows ((allocations ds).map Common.defn) k)) := by
      rw [parts,LinkResolve.strong,List.filter_append]
      change LinkResolve.strong _ ++ _ = _
      rw [eq]; rfl
    simp [winnerOf,split]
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
    have split : LinkResolve.strong (rows (normalizeDefs ds) k) = e :: LinkResolve.strong rest := by
      rw [parts,LinkResolve.strong,List.filter_append]
      change LinkResolve.strong _ ++ _ = _
      rw [none_strong weak,eq]
      simp [LinkResolve.strong,hard]
    simp [winnerOf,split,he]
  · have empty_ : rows ((allocations ds).map Common.defn) k = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro x h
      obtain ⟨m,e⟩ := List.mem_filter.mp h
      obtain ⟨c,held,rfl⟩ := List.mem_map.mp m
      have := (pending_iff.mp (allocation.mpr ⟨c,held,beq_iff_eq.mp e⟩)).1
      exact this none_
    rw [winnerOf,parts,empty_,List.append_nil,none_strong weak]
    rfl

/-! ## Some definitions left out -/

private theorem filtered (ds : List Defn) (p : Defn → Bool) (k : Nat) :
    rows (ordinaryDefs (ds.filter p)) k = (rows (ordinaryDefs ds) k).filter p := by
  simp only [rows,ordinaryDefs,List.filter_filter]
  exact List.filter_congr fun d _ => by cases p d <;> simp

private theorem asked {ds : List Defn} {p : Defn → Bool} (shared : ∀ d ∈ ds, d.common.isSome = true → p d = true) (k : Nat) :
    requests (ds.filter p) k = requests ds k := by
  simp only [requests,List.filter_filter]
  refine List.filter_congr fun d m => ?_
  cases c : d.common.isSome with
  | false => simp
  | true => simp [shared d m c]

/-- A strong or tentative definition makes the winner a strong one. -/
theorem winner_strong {ds : List Defn} {k : Nat} {d e : Defn} (mem : d ∈ ds) (key : d.key = k) (strong_ : d.weak = false)
    (win : winnerOf ds k = some e) : e.weak = false := by
  have all := winner ds k
  cases first : (LinkResolve.strong (rows (ordinaryDefs ds) k)).head? with
  | some x =>
    obtain rfl := Option.some.inj (win.symm.trans (all.strong x first))
    obtain ⟨rest,eq⟩ := List.head?_eq_some_iff.mp first
    have picked : e ∈ LinkResolve.strong (rows (ordinaryDefs ds) k) := by rw [eq]; exact List.mem_cons_self
    simpa using (List.mem_filter.mp picked).2
  | none =>
    have weak : ∀ d ∈ rows (ordinaryDefs ds) k, d.weak = true := by
      intro d m
      have := List.filter_eq_nil_iff.mp (List.head?_eq_none_iff.mp first) d m
      simpa using this
    cases common : d.common with
    | none =>
      have : d ∈ rows (ordinaryDefs ds) k := by simp [rows,ordinaryDefs,mem,common,key]
      rw [weak d this] at strong_; cases strong_
    | some _ =>
      have some_ : requests ds k ≠ [] := List.ne_nil_of_mem (a := d) (by simp [requests,mem,common,key])
      obtain rfl := Option.some.inj (win.symm.trans (all.tentative weak some_))
      rfl

theorem summary_kept {ds : List Defn} {p : Defn → Bool} (shared : ∀ d ∈ ds, d.common.isSome = true → p d = true) (k : Nat) :
    (summary (ds.filter p) k).size = (summary ds k).size ∧ (summary (ds.filter p) k).alignment = (summary ds k).alignment := by
  simp only [summary,asked shared,and_self]

/-- A name has no winner only if nothing defines it. -/
theorem winner_none {ds : List Defn} {k : Nat} (none_ : winnerOf ds k = none) {d : Defn} (mem : d ∈ ds) : d.key ≠ k := by
  intro key
  have out := winner ds k
  rw [none_] at out
  have weak : ∀ d ∈ rows (ordinaryDefs ds) k, d.weak = true := fun x mx => by
    cases hard : x.weak with
    | true => rfl
    | false =>
      have : x ∈ LinkResolve.strong (rows (ordinaryDefs ds) k) := List.mem_filter.mpr ⟨mx,by simp [hard]⟩
      cases first : (LinkResolve.strong (rows (ordinaryDefs ds) k)).head? with
      | none => rw [List.head?_eq_none_iff.mp first] at this; cases this
      | some y => cases out.strong y first
  have quiet : requests ds k = [] := Classical.byContradiction fun some_ => by cases out.tentative weak some_
  cases plain : d.common with
  | none =>
    have : d ∈ rows (ordinaryDefs ds) k := by simp [rows,ordinaryDefs,mem,plain,key]
    rw [List.head?_eq_none_iff.mp (out.weak weak quiet).symm] at this; cases this
  | some c =>
    unfold requests at quiet
    simp only [List.filter_eq_nil_iff] at quiet
    exact quiet d mem (by simp [plain,key])

/-- What the winner becomes if some definitions are left out, but no tentative one. If the winner is not among them, it stays. -/
theorem winner_kept {ds : List Defn} {p : Defn → Bool} (shared : ∀ d ∈ ds, d.common.isSome = true → p d = true) (k : Nat) :
    winnerOf (ds.filter p) k = winnerOf ds k ∧ ((summary (ds.filter p) k).pending → (summary ds k).pending) ∨
      ∃ t, winnerOf ds k = some t ∧ t ∈ ds ∧ t.key = k ∧ p t = false := by
  have all := winner ds k
  have some_ := winner (ds.filter p) k
  have asks := asked shared k
  have stored : (summary (ds.filter p) k).storage k = (summary ds k).storage k := by
    simp only [summary,Summary.storage,asks]
  have inside {d : Defn} (m : d ∈ rows (ordinaryDefs ds) k) : d ∈ ds ∧ d.key = k := by
    obtain ⟨m,e⟩ := List.mem_filter.mp m
    exact ⟨(List.mem_filter.mp m).1,by simpa using e⟩
  cases first : (LinkResolve.strong (rows (ordinaryDefs ds) k)).head? with
  | some d =>
    have win := all.strong d first
    obtain ⟨rest,eq⟩ := List.head?_eq_some_iff.mp first
    have picked : d ∈ LinkResolve.strong (rows (ordinaryDefs ds) k) := by simp [eq]
    obtain ⟨mem,hard⟩ := List.mem_filter.mp picked
    cases keep : p d with
    | true =>
      have : LinkResolve.strong (rows (ordinaryDefs (ds.filter p)) k) = (LinkResolve.strong (rows (ordinaryDefs ds) k)).filter p := by
        rw [filtered,LinkResolve.strong,LinkResolve.strong,List.filter_filter,List.filter_filter]
        exact List.filter_congr fun d _ => Bool.and_comm _ _
      refine .inl ⟨?_,fun open_ => ?_⟩
      · rw [win]
        exact some_.strong d (by rw [this,eq,List.filter_cons_of_pos keep]; rfl)
      · have m : d ∈ rows (ordinaryDefs (ds.filter p)) k := by rw [filtered]; exact List.mem_filter.mpr ⟨mem,keep⟩
        obtain ⟨m,key⟩ := List.mem_filter.mp m
        obtain ⟨m,plain⟩ := List.mem_filter.mp m
        exact absurd ⟨d,m,by simpa using plain,by simpa using hard,by simpa using key⟩ (pending_iff.mp open_).2
    | false => exact .inr ⟨d,win,(inside mem).1,(inside mem).2,keep⟩
  | none =>
    have weak : ∀ d ∈ rows (ordinaryDefs ds) k, d.weak = true := by
      intro d m
      have := List.filter_eq_nil_iff.mp (List.head?_eq_none_iff.mp first) d m
      simpa using this
    have weak' : ∀ d ∈ rows (ordinaryDefs (ds.filter p)) k, d.weak = true := by
      intro d m
      rw [filtered] at m
      exact weak d (List.mem_filter.mp m).1
    have free : (summary (ds.filter p) k).pending → (summary ds k).pending := fun open_ => by
      refine pending_iff.mpr ⟨asks ▸ (pending_iff.mp open_).1,?_⟩
      rintro ⟨d,m,plain,hard,key⟩
      have := weak d (by simp [rows,ordinaryDefs,m,plain,key])
      simp_all
    by_cases none_ : requests ds k = []
    · have win := all.weak weak none_
      have win' := some_.weak weak' (asks.trans none_)
      cases rowsEq : rows (ordinaryDefs ds) k with
      | nil => exact .inl ⟨by rw [win,win',filtered,rowsEq]; rfl,free⟩
      | cons d rest =>
        cases keep : p d with
        | true => exact .inl ⟨by rw [win,win',filtered,rowsEq,List.filter_cons_of_pos keep]; rfl,free⟩
        | false =>
          have mem : d ∈ rows (ordinaryDefs ds) k := by simp [rowsEq]
          exact .inr ⟨d,by rw [win,rowsEq]; rfl,(inside mem).1,(inside mem).2,keep⟩
    · exact .inl ⟨by rw [all.tentative weak none_,some_.tentative weak' (by rwa [asks]),stored],free⟩

#print axioms winner_strong
#print axioms winner_kept
end LinkResolve.Visit
