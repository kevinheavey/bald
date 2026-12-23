import LinkResolveArchive

/-! When the order of loading archive members does not matter. A linker
can work through its references in any order, on any number of threads, if
no wanted name has two providers. It then loads the members that the
reference loads. With two providers the order can decide, so a linker has
to follow the order of the reference. -/
namespace LinkResolve

/-- The members that a chain of strong references leads to. -/
inductive Needed (mode : ArchiveMode) (reg pool : List Object) : Object → Prop
  | regular {o} : o ∈ reg → Needed mode reg pool o
  | pulled {p d o} : Needed mode reg pool p → d ∈ demands mode [p] → d.ref.weak = false →
      ¬Served reg d → o ∈ pool → Offers mode d o → Needed mode reg pool o

/-- Every name that a needed object still wants has one provider. -/
def Alone (mode : ArchiveMode) (reg pool : List Object) : Prop :=
  ∀ p, Needed mode reg pool p → ∀ d ∈ demands mode [p], d.ref.weak = false → ¬Served reg d →
    ∀ o ∈ pool, Offers mode d o → ∀ q ∈ pool, (∃ x ∈ q.defs, Answers d x) → q = o

theorem demands_of {mode : ArchiveMode} {live : List Object} {d : Demand} :
    d ∈ demands mode live ↔ ∃ p ∈ live, d ∈ demands mode [p] := by
  simp [demands]

theorem Served.mono {live more : List Object} {d : Demand} (h : Served live d) (sub : ∀ o ∈ live, o ∈ more) :
    Served more d := by
  obtain ⟨o,mem,x⟩ := h
  exact ⟨o,sub o mem,x⟩

/-- Any way to load only needed members until no reference is left gives
the same set. -/
theorem needed_exact {mode : ArchiveMode} {reg pool live : List Object} (alone : Alone mode reg pool)
    (starts : ∀ o ∈ reg, o ∈ live) (sound : ∀ o ∈ live, Needed mode reg pool o)
    (source : ∀ o ∈ live, o ∈ reg ∨ o ∈ pool) (done : Settled mode live pool) (o : Object) :
    o ∈ live ↔ Needed mode reg pool o := by
  refine ⟨sound o,fun need => ?_⟩
  induction need with
  | regular mem => exact starts _ mem
  | @pulled p d o need ask hard missing member offer owner =>
    obtain ⟨q,chosen,x,row,hit⟩ := done d (demands_of.mpr ⟨p,owner,ask⟩) hard o member offer
    rcases source q chosen with first | second
    · exact (missing ⟨q,first,x,row,hit⟩).elim
    · exact alone p need d ask hard missing o member offer q second ⟨x,row,hit⟩ ▸ chosen

/-- Loading in some order: each step may take any open reference and any
of its providers. -/
inductive Run (mode : ArchiveMode) : List Object → List Object → List Object → Prop
  | stop {live pool} : Settled mode live pool → Run mode live pool live
  | step {live pool rest d o result} : d ∈ demands mode live → Eligible mode live (d,o) → o ∈ pool →
      (∀ x, x ∈ pool ↔ x = o ∨ x ∈ rest) → Run mode (live ++ [o]) rest result → Run mode live pool result

/-- The reference is one of these runs. -/
theorem Trace.run {mode live pool result} (t : Trace mode live pool result) : Run mode live pool result := by
  induction t with
  | stop done => exact .stop done
  | @step live pool o result pull _ ih =>
    have member := pull.member
    obtain ⟨d,ok,before,after,eq,_⟩ := pull
    have ask : d ∈ demands mode live := (probes_iff.mp (show (d,o) ∈ probes mode live pool by simp [eq])).1
    refine .step ask ok member (fun x => ?_) ih
    rw [(remainder_perm ..).mem_iff]
    by_cases same : x = o
    · simp [same,member]
    · simp [same,List.mem_erase_of_ne same]

theorem Run.keeps {mode live pool result} (t : Run mode live pool result) :
    (∀ o ∈ live, o ∈ result) ∧ (∀ o ∈ result, o ∈ live ∨ o ∈ pool) := by
  induction t with
  | stop => exact ⟨fun _ h => h,fun _ h => .inl h⟩
  | @step live pool rest d o result _ _ member split _ ih =>
    refine ⟨fun x h => ih.1 x (by simp [h]),fun x h => ?_⟩
    rcases ih.2 x h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact .inl h
      · exact .inr (by simpa using List.mem_singleton.mp h ▸ member)
    · exact .inr ((split x).mpr (.inr h))

theorem Run.settled {mode live pool result} (t : Run mode live pool result) :
    Settled mode result (live ++ pool) := by
  induction t with
  | @stop live pool done =>
    intro d ask hard o source offer
    rcases List.mem_append.mp source with h | h
    · obtain ⟨_,x,row,hit,_⟩ := offer
      exact ⟨o,h,x,row,hit⟩
    · exact done d ask hard o h offer
  | @step live pool rest d o result _ _ _ split _ ih =>
    intro d ask hard x source offer
    refine ih d ask hard x ?_ offer
    rcases List.mem_append.mp source with h | h
    · simp [h]
    · rcases (split x).mp h with rfl | h <;> simp [*]

theorem Run.sound {mode reg all live pool result} (t : Run mode live pool result)
    (starts : ∀ o ∈ reg, o ∈ live) (inside : ∀ o ∈ pool, o ∈ all)
    (so : ∀ o ∈ live, Needed mode reg all o) : ∀ o ∈ result, Needed mode reg all o := by
  induction t with
  | stop => exact so
  | @step live pool rest d o result ask ok member split _ ih =>
    refine ih (fun x h => by simp [starts x h]) (fun x h => inside x ((split x).mpr (.inr h))) fun x h => ?_
    rcases List.mem_append.mp h with h | h
    · exact so x h
    · obtain ⟨p,owner,one⟩ := demands_of.mp ask
      cases List.mem_singleton.mp h
      exact .pulled (so p owner) one ok.1 (fun s => ok.2.1 (s.mono starts)) (inside _ member) ok.2.2

/-- Every order loads the needed members and no others. -/
theorem Run.exact {mode reg pool result} (alone : Alone mode reg pool) (t : Run mode reg pool result)
    (o : Object) : o ∈ result ↔ Needed mode reg pool o :=
  needed_exact alone t.keeps.1 (t.sound (fun _ h => h) (fun _ h => h) fun _ h => .regular h) t.keeps.2
    (fun d ask hard x member offer => t.settled d ask hard x (by simp [member]) offer) o

/-- So it loads what the reference loads. -/
theorem Run.same {i : Input} {result} (alone : Alone i.mode i.regular i.archive)
    (t : Run i.mode i.regular i.archive result) (o : Object) : o ∈ result ↔ o ∈ select i := by
  rw [t.exact alone,((select_exact i _).mp rfl).run.exact alone]

theorem select_needed {i : Input} (alone : Alone i.mode i.regular i.archive) (o : Object) :
    o ∈ select i ↔ Needed i.mode i.regular i.archive o := ((select_exact i _).mp rfl).run.exact alone o

/-! With two providers the order can matter, so `Alone` is needed. -/

private def member (slot : Nat) (defs : List Nat) (uses : List Nat) : Object :=
  ⟨[],defs.map fun k => ⟨k,0,0,1,0,0,none⟩,[],some slot,[],[],[],uses.map fun k => ⟨k,false⟩,{}⟩

private def both : Input := ⟨[member 0 [] [1,2]],[member 1 [1] [],member 2 [1,2] []],.gnu⟩

/-- The reference reaches the member with one name first and needs both.
A linker that starts with the second name needs only the other. -/
theorem order_matters : select both = both.regular ++ both.archive ∧
    Run both.mode both.regular both.archive [member 0 [] [1,2],member 2 [1,2] []] := by
  refine ⟨by decide,.step (d := ⟨member 0 [] [1,2],⟨2,false⟩,false⟩) (o := member 2 [1,2] []) (rest := [member 1 [1] []])
    (by decide) ((eligible_iff _ _ _).mp (by decide)) (by decide) (fun x => by simp [both,or_comm])
    (.stop ((stop_iff _ _ _).mp (by decide)))⟩

#print axioms Run.same
end LinkResolve
