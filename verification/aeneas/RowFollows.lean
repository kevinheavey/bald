import ArrangeRows
import NamedBounds

/-! `NamedBounds.Follows` from the packed row of an output section, for the names that stand for its ends. -/
open LinkObjects LinkPlan LinkReference BaldStage
namespace RowFollows
open NamedBounds (Follows)

/-- The row has these inputs in order. Between them it can have empty ones that move nothing, such as those
that the reference leaves out. -/
inductive Thin : List Part → List Cargo → Prop
  | nil : Thin [] []
  | part {p ps xs} (rest : Thin ps xs) : Thin (p :: ps) (cargo p :: xs)
  | skip {x ps xs} (empty : x.2.room = 0) (loose : x.2.align = 1) (rest : Thin ps xs) : Thin ps (x :: xs)

theorem up_round (a n : Nat) : RunPacking.up a n = Packing.roundTo a n := by
  unfold RunPacking.up Packing.roundTo
  rw [Nat.mul_comm]
  by_cases h : a = 0
  · simp [h]
  · rw [show n + (a-1) = n + a - 1 by omega]

theorem up_one (n : Nat) : RunPacking.up 1 n = n := by unfold RunPacking.up; omega

theorem follows_from {g : Plan} {qs : List Part} {xs : List Cargo} (thin : Thin qs xs) : ∀ n,
    (∀ q ∈ qs, ∀ m, (cargo q,m) ∈ xs.zip (RunPacking.pack n (xs.map Prod.snd)).1 → (g.place q.block.id).2 = m) →
    Follows g n qs (RunPacking.pack n (xs.map Prod.snd)).2 := by
  induction thin with
  | nil => intro n _; exact rfl
  | @part p ps xs _ ih =>
    intro n placed
    have here : (g.place p.block.id).2 = RunPacking.up (max 1 p.alignment) n := placed p List.mem_cons_self _ (by
      simp only [List.map_cons,RunPacking.pack,List.zip_cons_cons]; exact List.mem_cons_self)
    refine ⟨here.trans (up_round ..),?_⟩
    rw [here]
    exact ih _ fun q mq m mm => placed q (List.mem_cons_of_mem _ mq) m (by
      simp only [List.map_cons,RunPacking.pack,List.zip_cons_cons]; exact List.mem_cons_of_mem _ mm)
  | @skip x ps xs empty loose _ ih =>
    intro n placed
    have same : RunPacking.up x.2.align n + x.2.room = n := by rw [loose,empty,up_one]; rfl
    simp only [List.map_cons,RunPacking.pack] at placed ⊢
    rw [same] at placed ⊢
    exact ih n fun q mq m mm => placed q mq m (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ mm)

/-- **The inputs of a section follow each other** from its start to its end, if the row fills the section. -/
theorem follows_row {d sizes} {σ : Type} [bald_output_apply_types.Foreign σ] {s : Sections} {m : BaldStage.Match} {b : BaldStage.Binding σ} {t : Target}
    {out : Nat → Nat} {items : Nat → List Cargo} (R : Rows d sizes s m b t out items) {g : Plan} {k : Nat} {qs : List Part}
    (thin : Thin qs (items k)) (home : ∀ q ∈ qs, out q.block.id = k)
    (place : ∀ q ∈ qs, g.place q.block.id = seatOf out items q.block.id) {size : Nat}
    (full : size = (RunPacking.pack 0 ((items k).map Prod.snd)).2) : Follows g 0 qs size ∧ ∀ q ∈ qs, (g.place q.block.id).1 = k := by
  subst full
  refine ⟨follows_from thin 0 fun q mq n mn => ?_,fun q mq => by rw [place q mq]; exact home q mq⟩
  have := R.seat (p := q) (n := n) (by rw [home q mq]; exact mn)
  rw [place q mq,this]

/-- A name in C has no dot, so only `LARGE_COMMON` has an output section of another name. -/
theorem c_name {n : List Nat} (id_ : sectionIdentifier n = true) (small : n ≠ LinkReserved.ascii "LARGE_COMMON") (a : List Nat) :
    LinkArrays.canonical a = n ↔ Named.outputName a = n := by
  have head : n.head? ≠ some 46 := by
    cases n with
    | nil => cases id_
    | cons c cs =>
      intro h
      cases Option.some.inj h
      simp [sectionIdentifier] at id_
  have dots : ∀ r ∈ Named.collected, (LinkReserved.ascii r.name).head? = some 46 := by decide +kernel
  have arrays : ∀ k : LinkArrays.Family, k.name.head? = some 46 := by intro k; cases k <;> decide
  have spelt : ∀ r ∈ Named.collected, (∀ x ∈ r.names, (LinkReserved.ascii x).head? = some 46) ∧
      (∀ x ∈ r.alone, LinkReserved.ascii x = LinkReserved.ascii "LARGE_COMMON" ∨ (LinkReserved.ascii x).head? = some 46) ∧
      ∀ x ∈ r.starts, (LinkReserved.ascii x).head? = some 46 := by decide +kernel
  have pre {x n : List Nat} (h : x.isPrefixOf n = true) (d : x.head? = some 46) : n.head? = some 46 := by
    obtain ⟨t,rfl⟩ := List.isPrefixOf_iff_prefix.mp h
    cases x with
    | nil => cases d
    | cons c cs => exact d
  have grown (x : String) (d : (LinkReserved.ascii x).head? = some 46) : (LinkReserved.ascii (x ++ ".")).head? = some 46 := by
    have : LinkReserved.ascii (x ++ ".") = LinkReserved.ascii x ++ LinkReserved.ascii "." := by simp [LinkReserved.ascii]
    rw [this]
    cases h : LinkReserved.ascii x with
    | nil => rw [h] at d; cases d
    | cons c cs => rw [h] at d; exact d
  constructor
  · intro eq
    have same : a = n := by
      unfold LinkArrays.canonical LinkArrays.rename at eq
      cases f : LinkArrays.family a with
      | none => rw [f] at eq; exact eq
      | some k => rw [f] at eq; exact absurd (eq ▸ arrays k) head
    subst same
    unfold Named.outputName Named.collector
    rw [List.find?_eq_none.mpr]
    · rfl
    · intro r mr yes
      obtain ⟨names,alone,starts⟩ := spelt r mr
      simp only [Bool.or_eq_true,List.any_eq_true,beq_iff_eq] at yes
      rcases yes with (⟨x,mx,e | e⟩ | ⟨x,mx,e⟩) | ⟨x,mx,e⟩
      · exact head (e ▸ names x mx)
      · exact head (pre e (grown x (names x mx)))
      · rcases alone x mx with h | h
        · exact small (e.trans h)
        · exact head (e ▸ h)
      · exact head (pre e (starts x mx))
  · intro eq
    have same : a = n := by
      unfold Named.outputName at eq
      cases f : Named.collector a with
      | none => rw [f] at eq; exact eq
      | some r => rw [f] at eq; exact absurd (eq ▸ dots r (List.mem_of_find?_eq_some f)) head
    subst same
    unfold LinkArrays.canonical LinkArrays.rename
    cases f : LinkArrays.family a with
    | none => rfl
    | some k =>
      exfalso
      have none_ : LinkArrays.classify a = none := by
        have no : ¬a.head? = some 46 := head
        unfold LinkArrays.classify LinkArrays.modern LinkArrays.legacy
        simp [no,guard,failure]
      unfold LinkArrays.family at f
      rw [none_] at f; cases f

/-- **The inputs that share a section with the first one of a name** are those that GNU ld puts there. -/
theorem leads {ps qs : List Part} {ids : List Nat} {n : List Nat} {out : Nat → Nat} {k : Nat} (unique : (ps.map (·.block.id)).Nodup)
    (meets : ∀ p ∈ ps, ∀ q ∈ ps, out q.block.id = out p.block.id ↔ Named.together p q = true)
    (called : ∀ p ∈ ps, ids.contains p.block.id = true ↔ Named.outputName p.name = n)
    (first : ∀ p, (ps.filter fun p => ids.contains p.block.id).head? = some p → out p.block.id = k)
    (some_ : (ps.filter fun p => ids.contains p.block.id) ≠ [])
    (once : qs.Nodup) (holds : ∀ q, q ∈ qs ↔ q ∈ ps ∧ out q.block.id = k) :
    qs.Perm (Named.leading (ps.filter fun p => ids.contains p.block.id)) := by
  have distinct : ps.Nodup := unique.of_map _
  cases h : ps.filter fun p => ids.contains p.block.id with
  | nil => exact absurd h some_
  | cons p l =>
    have mp : p ∈ ps.filter fun p => ids.contains p.block.id := by rw [h]; exact List.mem_cons_self
    obtain ⟨here,mine⟩ := List.mem_filter.mp mp
    have at_ := first p (by rw [h]; rfl)
    show qs.Perm ((p :: l).filter (Named.together p))
    rw [← h]
    refine (List.perm_ext_iff_of_nodup once ((distinct.filter _).filter _)).mpr fun q => ?_
    rw [holds,List.mem_filter,List.mem_filter]
    constructor
    · rintro ⟨mq,eq⟩
      have near := (meets p here q mq).mp (eq.trans at_.symm)
      refine ⟨⟨mq,(called q mq).mpr ?_⟩,near⟩
      unfold Named.together at near
      rw [Bool.and_eq_true,beq_iff_eq] at near
      exact near.1.trans ((called p here).mp mine)
    · rintro ⟨⟨mq,_⟩,near⟩
      exact ⟨mq,((meets p here q mq).mpr near).trans at_⟩

/-- A request names the parts that it is called after. -/
theorem requested {opt : LinkOptions} {i : LinkResolve.Input} {ps : List Part} {e : SectionBounds.Edge} (h : e ∈ SectionBounds.requests opt i ps) :
    e.ids = ((SectionBounds.surviving i ps opt).filter (fun p => LinkArrays.canonical p.name == e.secName)).map (·.block.id) := by
  unfold SectionBounds.requests at h
  obtain ⟨m,_⟩ := List.mem_filter.mp h
  obtain ⟨n,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨b,_,m⟩ := List.mem_filterMap.mp m
  unfold SectionBounds.edge at m
  dsimp only at m
  split at m
  · cases m; rfl
  · cases m

/-- **A section holds the inputs that GNU ld puts beside the first one of its name.** This is the hypothesis `inputs` of
`NamedBounds.spans`, for GNU mode. -/
theorem row_leads {d sizes} {σ : Type} [bald_output_apply_types.Foreign σ] {s : Sections} {m : BaldStage.Match} {b : BaldStage.Binding σ} {t : Target}
    {out : Nat → Nat} {items : Nat → List Cargo} (R : Rows d sizes s m b t out items) {qs : List Part} {ids n : List Nat} {k : Nat}
    (unique : (t.job.parts.map (·.block.id)).Nodup) (called : ∀ p ∈ t.job.parts, ids.contains p.block.id = true ↔ Named.outputName p.name = n)
    (first : ∀ p, (t.job.parts.filter fun p => ids.contains p.block.id).head? = some p → out p.block.id = k)
    (some_ : (t.job.parts.filter fun p => ids.contains p.block.id) ≠ []) (once : qs.Nodup)
    (holds : ∀ q, q ∈ qs ↔ q ∈ t.job.parts ∧ out q.block.id = k) :
    qs.Perm (Named.leading (t.job.parts.filter fun p => ids.contains p.block.id)) :=
  leads unique R.meets called first some_ once holds

#print axioms follows_row
#print axioms c_name
#print axioms requested
#print axioms row_leads
end RowFollows
