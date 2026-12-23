import LinkResolve

namespace LinkResolve

/-! A declarative extraction certificate specifies the priority of a
request and its provider. The plain policy consumes demands in order.
In upgrade modes an earlier archive member gets the first chance to
override a tentative declaration. -/

def First {α : Type} (P : α → Prop) (xs : List α) (x : α) : Prop :=
  P x ∧ ∃ before after, xs = before ++ x :: after ∧ ∀ y ∈ before, ¬P y

def Provides (k : Nat) (o : Object) : Prop :=
  ∃ d ∈ o.defs, d.key = k

def Supplied (live : List Object) (k : Nat) : Prop :=
  ∃ o ∈ live, Provides k o

def Answers (d : Demand) (x : Defn) : Prop :=
  x.key = d.ref.key ∧ (d.upgrade = false ∨ (x.weak = false ∧ x.common = none))

def Served (live : List Object) (d : Demand) : Prop :=
  ∃ o ∈ live, ∃ x ∈ o.defs, Answers d x

def Offers (mode : ArchiveMode) (d : Demand) (o : Object) : Prop :=
  (mode ≠ .fortran ∨ d.upgrade = false ∨ d.owner.fileSlot.getD 0 < o.fileSlot.getD 0) ∧
    ∃ x ∈ o.defs, Answers d x ∧ (d.upgrade = false ∨ mode ≠ .gnu ∨ x.kind ≠ 2)

def Eligible (mode : ArchiveMode) (live : List Object) (p : Demand × Object) : Prop :=
  p.1.ref.weak = false ∧ ¬Served live p.1 ∧ Offers mode p.1 p.2

def Pull (mode : ArchiveMode) (live pool : List Object) (o : Object) : Prop :=
  ∃ d, First (Eligible mode live) (probes mode live pool) (d,o)

def Settled (mode : ArchiveMode) (live pool : List Object) : Prop :=
  ∀ d ∈ demands mode live, d.ref.weak = false → ∀ o ∈ pool, Offers mode d o → Served live d

def Closed (live pool : List Object) : Prop :=
  ∀ r ∈ live.flatMap Object.refs, r.weak = false → Supplied pool r.key → Supplied live r.key

inductive Trace (mode : ArchiveMode) : List Object → List Object → List Object → Prop
  | stop {live pool} : Settled mode live pool → Trace mode live pool live
  | step {live pool o result} : Pull mode live pool o →
      Trace mode (live ++ [o]) (remainder mode pool o) result → Trace mode live pool result

abbrev Input.extraction (i : Input) (os : List Object) :=
  Trace i.mode i.regular i.archive os

theorem provides_iff (k : Nat) (o : Object) : provides k o = true ↔ Provides k o := by
  simp [provides, Provides]

theorem probes_iff {mode : ArchiveMode} {live pool : List Object} {p : Demand × Object} :
    p ∈ probes mode live pool ↔ p.1 ∈ demands mode live ∧ p.2 ∈ pool := by
  obtain ⟨d,o⟩ := p
  unfold probes
  split
  · simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq]
    constructor
    · rintro ⟨_,a,_,b,rfl,rfl⟩; exact ⟨a,b⟩
    · rintro ⟨a,b⟩; exact ⟨d,a,o,b,rfl,rfl⟩
  · simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq]
    constructor
    · rintro ⟨_,a,_,b,rfl,rfl⟩; exact ⟨b,a⟩
    · rintro ⟨a,b⟩; exact ⟨o,b,d,a,rfl,rfl⟩

theorem eligible_iff (mode live p) : eligible mode live p = true ↔ Eligible mode live p := by
  obtain ⟨d,o⟩ := p
  simp only [eligible,Eligible,Offers,Served,availableLater,Answers,answers,
    Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq,
    Bool.not_eq_true',← Bool.not_eq_true (b := live.any _),List.any_eq_true,Option.isNone_iff_eq_none,
    and_assoc,or_assoc]

theorem choose_eq (mode live pool) :
    choose mode live pool = (probes mode live pool).find? (eligible mode live) := by
  unfold choose probes
  split <;> simp only [List.find?_flatMap,List.find?_map,Function.comp_def]

theorem choose_iff (mode live pool p) :
    choose mode live pool = some p ↔ First (Eligible mode live) (probes mode live pool) p := by
  simp only [choose_eq,List.find?_eq_some_iff_append,First,eligible_iff,
    Bool.not_eq_true',← Bool.not_eq_true,eligible_iff]

theorem next_iff (mode live pool o) : next mode live pool = some o ↔ Pull mode live pool o := by
  simp [next,Pull,Option.map_eq_some_iff,choose_iff]

theorem done_iff (mode live pool) : choose mode live pool = none ↔ Settled mode live pool := by
  rw [choose_eq,List.find?_eq_none]
  simp only [eligible_iff,Eligible,probes_iff,Settled]
  constructor
  · intro no d m hard o member provider
    exact Classical.byContradiction fun missing => no (d,o) ⟨m,member⟩ ⟨hard,missing,provider⟩
  · rintro done ⟨d,o⟩ ⟨m,member⟩ ⟨hard,missing,provider⟩
    exact missing (done d m hard o member provider)

theorem stop_iff (mode live pool) : next mode live pool = none ↔ Settled mode live pool := by
  simp only [next,Option.map_eq_none_iff,done_iff]

theorem Pull.member {mode live pool o} (h : Pull mode live pool o) : o ∈ pool := by
  obtain ⟨d,_,before,after,eq,_⟩ := h
  exact (probes_iff.mp (show (d,o) ∈ probes mode live pool by simp [eq])).2

theorem Pull.provides {mode live pool o} (h : Pull mode live pool o) : ∃ k, Provides k o := by
  obtain ⟨d,⟨_,_,_,x,m,key,_⟩,_⟩ := h
  exact ⟨d.ref.key,x,m,key.1⟩

theorem drain_trace (mode : ArchiveMode) (n : Nat) (live pool : List Object) (fuel : pool.length ≤ n) :
    Trace mode live pool (drain mode n live pool) := by
  induction n generalizing live pool with
  | zero =>
    have empty : pool = [] := by simpa using fuel
    exact .stop (by simp [Settled,empty])
  | succ n ih =>
    rw [drain]
    split
    · rename_i h
      exact .stop ((stop_iff _ _ _).mp h)
    · rename_i o h
      have hp := (next_iff _ _ _ _).mp h
      refine .step hp (ih _ _ ?_)
      rw [(remainder_perm ..).length_eq,List.length_erase_of_mem hp.member]
      omega

theorem Trace.unique {mode live pool result} (t : Trace mode live pool result) :
    result = drain mode pool.length live pool := by
  induction t with
  | @stop live pool done =>
    cases pool with
    | nil => rfl
    | cons o rest => simp only [List.length_cons,drain,(stop_iff _ _ _).mpr done]
  | @step live pool o result pull _ ih =>
    cases pool with
    | nil => simpa using pull.member
    | cons h rest =>
      rw [(remainder_perm ..).length_eq,List.length_erase_of_mem pull.member,List.length_cons,Nat.add_sub_cancel] at ih
      simp only [List.length_cons,drain,(next_iff _ _ _ _).mpr pull,ih]

theorem select_exact (i : Input) (os : List Object) : select i = os ↔ i.extraction os := by
  constructor
  · rintro rfl
    exact drain_trace _ _ _ _ (Nat.le_refl _)
  · exact fun t => t.unique.symm

theorem Trace.settled {mode live pool result} (t : Trace mode live pool result) :
    Settled mode result (live ++ pool) := by
  induction t with
  | @stop live pool done =>
    rintro d mem hard o source hp
    rcases List.mem_append.mp source with h | h
    · obtain ⟨_,x,m,hit,_⟩ := hp
      exact ⟨o,h,x,m,hit⟩
    exact done d mem hard o h hp
  | @step live pool o result _ _ ih =>
    intro d mem hard x source hp
    apply ih d mem hard x _ hp
    rcases List.mem_append.mp source with h | h
    · simp [h]
    · by_cases eq : x = o
      · simp [eq]
      · exact List.mem_append.mpr (.inr ((remainder_perm ..).mem_iff.mpr ((List.mem_erase_of_ne eq).mpr h)))

theorem Trace.closed {mode live pool result} (t : Trace mode live pool result) :
    Closed result (live ++ pool) := by
  rintro r mem hard ⟨o,source,x,row,name⟩
  obtain ⟨owner,chosen,use⟩ := List.mem_flatMap.mp mem
  have hit : ⟨owner,r,false⟩ ∈ demands mode result := by
    refine List.mem_flatMap.mpr ⟨owner,chosen,?_⟩
    split
    · exact List.mem_map_of_mem use
    exact List.mem_append_left _ (List.mem_map_of_mem use)
  obtain ⟨y,selected,z,defn,match'⟩ :=
    t.settled _ hit hard o source ⟨.inr (.inl rfl),x,row,⟨name,.inl rfl⟩,.inl rfl⟩
  exact ⟨y,selected,z,defn,match'.1⟩

theorem select_closed (i : Input) : Closed (select i) (i.regular ++ i.archive) :=
  ((select_exact _ _).mp rfl).closed

end LinkResolve
