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

/-! ## The order of the reference

GNU ld goes through the archive in order. A linker that loads members in
another order sees afterwards whether the result has the same order. -/

/-- What each loaded member was loaded for. -/
theorem Run.asked {mode live pool result} (t : Run mode live pool result) : ∃ xs, result = live ++ xs ∧
    ∀ a o b, xs = a ++ o :: b → ∃ p, (p ∈ live ∨ p ∈ a) ∧ ∃ d ∈ demands mode [p],
      d.ref.weak = false ∧ ¬Served live d ∧ Offers mode d o := by
  induction t with
  | stop => exact ⟨[],by simp,fun a o b h => by simp at h⟩
  | @step live pool rest d o result ask ok _ _ _ ih =>
    obtain ⟨xs,rfl,each⟩ := ih
    refine ⟨o :: xs,by simp,fun a x b h => ?_⟩
    cases a with
    | nil =>
      obtain ⟨rfl,_⟩ := List.cons.inj h
      obtain ⟨p,owner,one⟩ := demands_of.mp ask
      exact ⟨p,.inl owner,d,one,ok.1,ok.2.1,ok.2.2⟩
    | cons y a =>
      obtain ⟨rfl,tail⟩ := List.cons.inj h
      obtain ⟨p,place,e,one,hard,missing,offer⟩ := each a x b tail
      refine ⟨p,?_,e,one,hard,fun s => missing (s.mono (by simp +contextual)),offer⟩
      rcases place with h | h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · exact .inr (by simp [List.mem_singleton.mp h])
      · exact .inr (by simp [h])

/-- In a sublist, what comes before an element also does so in the list. -/
private theorem before {α} {a b pre post : List α} {o : α} (sub : (a ++ o :: b).Sublist (pre ++ o :: post))
    (once : (pre ++ o :: post).Nodup) : ∀ x ∈ a, x ∈ pre := by
  induction pre generalizing a with
  | nil =>
    cases a with
    | nil => simp
    | cons y a =>
      have fresh : o ∉ post := (List.nodup_cons.mp once).1
      rcases List.sublist_cons_iff.mp sub with h | ⟨r,eq,h⟩
      · exact (fresh (h.subset (by simp))).elim
      · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        exact (fresh (h.subset (by simp))).elim
  | cons z pre ih =>
    have tail := (List.nodup_cons.mp once).2
    rcases List.sublist_cons_iff.mp sub with h | ⟨r,eq,h⟩
    · intro x m
      exact List.mem_cons_of_mem _ (ih h tail x m)
    · cases a with
      | nil => simp
      | cons y a =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        intro x m
        rcases List.mem_cons.mp m with rfl | m
        · simp
        · exact List.mem_cons_of_mem _ (ih h tail x m)

private theorem kept {α} [DecidableEq α] {xs ys : List α} (sub : xs.Sublist ys) (once : ys.Nodup) :
    ys.filter (· ∈ xs) = xs := by
  induction sub with
  | slnil => rfl
  | @cons l r a sub ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp once
    rw [List.filter_cons_of_neg (by simpa using fun h => fresh (sub.subset h)),ih tail]
  | @cons_cons l r a sub ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp once
    rw [List.filter_cons_of_pos (by simp)]
    congr 1
    refine Eq.trans (List.filter_congr fun x m => ?_) (ih tail)
    have : x ≠ a := fun e => fresh (e ▸ m)
    simp [this]

/-- Each needed member is wanted by a regular file or by a needed member
in front of it. -/
def Forward (mode : ArchiveMode) (reg pool : List Object) : Prop :=
  ∀ pre o post, pool = pre ++ o :: post → Needed mode reg pool o →
    ∃ p, (p ∈ reg ∨ p ∈ pre) ∧ Needed mode reg pool p ∧ ∃ d ∈ demands mode [p],
      d.ref.weak = false ∧ ¬Served reg d ∧ Offers mode d o

open Classical in
/-- The scan stops at each needed member once. -/
private theorem scan {reg pool : List Object} (alone : Alone .gnu reg pool) (ahead : Forward .gnu reg pool)
    (once : pool.Nodup) (n : Nat) (rest pre skipped : List Object) (fuel : rest.length ≤ n) (whole : pool = pre ++ rest)
    (idle : ∀ o ∈ skipped, ¬Needed .gnu reg pool o) (inside : ∀ o ∈ skipped, o ∈ pool) :
    Trace .gnu (reg ++ pre.filter (Needed .gnu reg pool ·)) (rest ++ skipped)
      (reg ++ pool.filter (Needed .gnu reg pool ·)) := by
  induction n using Nat.strongRecOn generalizing rest pre skipped with | _ n again =>
  -- Only needed members can be asked for.
  have only : ∀ d ∈ demands .gnu (reg ++ pre.filter (Needed .gnu reg pool ·)), ∀ o ∈ pool,
      Eligible .gnu (reg ++ pre.filter (Needed .gnu reg pool ·)) (d,o) → Needed .gnu reg pool o := by
    intro d ask o mem ok
    obtain ⟨p,owner,one⟩ := demands_of.mp ask
    have need : Needed .gnu reg pool p := by
      rcases List.mem_append.mp owner with h | h
      · exact .regular h
      · simpa using (List.mem_filter.mp h).2
    exact .pulled need one ok.1 (fun s => ok.2.1 (s.mono (by simp +contextual))) mem ok.2.2
  have source : ∀ o ∈ rest ++ skipped, o ∈ pool := by
    intro o h
    rcases List.mem_append.mp h with h | h
    · rw [whole]; simp [h]
    · exact inside o h
  by_cases any : ∃ o ∈ rest, Needed .gnu reg pool o
  · -- Split at the first needed member that is left.
    obtain ⟨front,o,back,eq,need,first⟩ : ∃ front o back, rest = front ++ o :: back ∧
        Needed .gnu reg pool o ∧ ∀ x ∈ front, ¬Needed .gnu reg pool x := by
      clear only source idle inside whole fuel
      induction rest with
      | nil => simp at any
      | cons x xs ih =>
        by_cases h : Needed .gnu reg pool x
        · exact ⟨[],x,xs,rfl,h,by simp⟩
        · obtain ⟨o,mem,n⟩ := any
          obtain ⟨front,o,back,rfl,need,first⟩ := ih ⟨o,(List.mem_cons.mp mem).resolve_left fun e => h (e ▸ n),n⟩
          exact ⟨x :: front,o,back,rfl,need,by simp [h]; exact first⟩
    subst eq
    have place : pool = (pre ++ front) ++ o :: back := by rw [whole]; simp
    have fresh : o ∉ pre ++ front := by
      rw [place] at once
      exact fun m => (List.nodup_append.mp once).2.2 o m o (by simp) rfl
    have member : o ∈ pool := by rw [place]; simp
    obtain ⟨p,here,np,d,one,hard,missing,offer⟩ := ahead _ o back place need
    have owner : p ∈ reg ++ pre.filter (Needed .gnu reg pool ·) := by
      rcases here with h | h
      · simp [h]
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h,by simpa using np⟩)
        · exact (first p h np).elim
    have open_ : ¬Served (reg ++ pre.filter (Needed .gnu reg pool ·)) d := by
      rintro ⟨q,mem,x,row,hit⟩
      rcases List.mem_append.mp mem with h | h
      · exact missing ⟨q,h,x,row,hit⟩
      · have inPre := (List.mem_filter.mp h).1
        have same := alone p np d one hard missing o member offer q (by rw [whole]; simp [inPre]) ⟨x,row,hit⟩
        exact fresh (by simp [← same,inPre])
    have ask := demands_of.mpr ⟨p,owner,one⟩
    have found : next .gnu (reg ++ pre.filter (Needed .gnu reg pool ·)) ((front ++ o :: back) ++ skipped) = some o := by
      have quiet : front.findSome? (fun x => ((demands .gnu (reg ++ pre.filter (Needed .gnu reg pool ·))).find? fun d =>
          eligible .gnu (reg ++ pre.filter (Needed .gnu reg pool ·)) (d,x)).map (·,x)) = none := by
        refine List.findSome?_eq_none_iff.mpr fun x m => ?_
        rw [Option.map_eq_none_iff,List.find?_eq_none]
        exact fun e ask ok => first x m (only e ask x (by rw [place]; simp [m]) ((eligible_iff _ _ _).mp ok))
      have hit : ((demands .gnu (reg ++ pre.filter (Needed .gnu reg pool ·))).find? fun d =>
          eligible .gnu (reg ++ pre.filter (Needed .gnu reg pool ·)) (d,o)).isSome :=
        List.find?_isSome.mpr ⟨d,ask,(eligible_iff _ _ _).mpr ⟨hard,open_,offer⟩⟩
      obtain ⟨e,hit⟩ := Option.isSome_iff_exists.mp hit
      unfold next choose
      rw [ite_eq_right (by decide),List.append_assoc,List.findSome?_append,quiet,Option.none_or,List.cons_append,
        List.findSome?_cons,hit]
      rfl
    have pull := (next_iff _ _ _ _).mp found
    have left_ : remainder .gnu ((front ++ o :: back) ++ skipped) o = back ++ (skipped ++ front) := by
      have none_ : ∀ x ∈ front, x ≠ o := fun x m e => fresh (by simp [← e,m])
      have drop : ((front ++ o :: back) ++ skipped).dropWhile (· != o) = o :: (back ++ skipped) := by
        rw [List.append_assoc,List.dropWhile_append_of_pos (by simpa using none_)]
        simp
      have take : ((front ++ o :: back) ++ skipped).takeWhile (· != o) = front := by
        rw [List.append_assoc,List.takeWhile_append_of_pos (by simpa using none_)]
        simp
      unfold remainder
      rw [ite_eq_left rfl,drop,take]
      simp
    refine .step pull ?_
    have kept : reg ++ pre.filter (Needed .gnu reg pool ·) ++ [o] =
        reg ++ (pre ++ front ++ [o]).filter (Needed .gnu reg pool ·) := by
      have : front.filter (Needed .gnu reg pool ·) = [] :=
        List.filter_eq_nil_iff.mpr fun x m => by simpa using first x m
      simp [List.filter_append,this,need]
    rw [left_,kept]
    obtain _ | n := n
    · simp at fuel
    refine again n (by omega) back (pre ++ front ++ [o]) (skipped ++ front) (by simp at fuel; omega) (by rw [place]; simp) ?_ ?_
    · intro x h
      rcases List.mem_append.mp h with h | h
      · exact idle x h
      · exact first x h
    · intro x h
      rcases List.mem_append.mp h with h | h
      · exact inside x h
      · rw [place]; simp [h]
  · have rests : rest.filter (Needed .gnu reg pool ·) = [] :=
      List.filter_eq_nil_iff.mpr fun x m => by simpa using fun n => any ⟨x,m,n⟩
    have all : pool.filter (Needed .gnu reg pool ·) = pre.filter (Needed .gnu reg pool ·) := by
      have := congrArg (List.filter (Needed .gnu reg pool ·)) whole
      rw [List.filter_append,rests,List.append_nil] at this
      exact this
    rw [all]
    refine .stop fun d ask hard o mem offer => Classical.byContradiction fun missing => ?_
    have need := only d ask o (source o mem) ⟨hard,missing,offer⟩
    rcases List.mem_append.mp mem with h | h
    · exact any ⟨o,h,need⟩
    · exact idle o h need

/-- A run that ends up in archive order is the run of the reference, so
the members also have the same order. Otherwise a linker has to start
again in the order of the archive. -/
theorem Run.ordered {i : Input} {xs} (gnu : i.mode = .gnu) (alone : Alone i.mode i.regular i.archive)
    (once : i.archive.Nodup) (t : Run i.mode i.regular i.archive (i.regular ++ xs))
    (apart : ∀ o ∈ i.regular, o ∉ i.archive) (sorted : xs.Sublist i.archive) : select i = i.regular ++ xs := by
  classical
  obtain ⟨reg,pool,mode⟩ := i
  cases gnu
  simp only at *
  obtain ⟨ys,eq,asked⟩ := t.asked
  cases List.append_cancel_left eq
  have chosen : ∀ o ∈ pool, (Needed .gnu reg pool o ↔ o ∈ xs) := fun o m => by
    rw [← t.exact alone,List.mem_append]
    exact ⟨fun h => h.resolve_left fun r => apart o r m,.inr⟩
  have ahead : ∀ pre o post, pool = pre ++ o :: post → Needed .gnu reg pool o →
      ∃ p, (p ∈ reg ∨ p ∈ pre) ∧ Needed .gnu reg pool p ∧ ∃ d ∈ demands .gnu [p],
        d.ref.weak = false ∧ ¬Served reg d ∧ Offers .gnu d o := by
    intro pre o post place need
    obtain ⟨a,b,split⟩ := List.append_of_mem ((chosen o (by rw [place]; simp)).mp need)
    obtain ⟨p,here,d,one,hard,missing,offer⟩ := asked a o b split
    refine ⟨p,?_,?_,d,one,hard,missing,offer⟩
    · refine here.imp id fun m => before (o := o) (b := b) (post := post) ?_ ?_ p m
      · rw [← split,← place]; exact sorted
      · rw [← place]; exact once
    · exact (t.exact alone p).mp (List.mem_append.mpr (here.imp id fun m => by rw [split]; simp [m]))
  have whole := scan alone ahead once pool.length pool [] [] (Nat.le_refl _) rfl (by simp) (by simp)
  rw [List.filter_nil,List.append_nil,List.append_nil] at whole
  rw [(select_exact ⟨reg,pool,.gnu⟩ _).mpr whole,
    List.filter_congr (q := (decide <| · ∈ xs)) (fun o m => decide_eq_decide.mpr (chosen o m)),kept sorted once]

/-! ## Working through a queue -/

/-- A linker with a queue of demands. It drops a demand that is served or
that nothing answers, and otherwise loads a member for it. Then it adds the
demands of that member. It can leave out those that are served already, and
it can take the demands in any order. -/
inductive Queued (mode : ArchiveMode) (pool : List Object) : List Object → List Demand → List Object → Prop
  | done {live} : Queued mode pool live [] live
  | order {live queue again result} : queue.Perm again → Queued mode pool live again result → Queued mode pool live queue result
  | drop {live d queue result} : (Served live d ∨ ∀ o ∈ pool, ¬Offers mode d o) →
      Queued mode pool live queue result → Queued mode pool live (d :: queue) result
  | load {live d queue o more result} : d ∈ demands mode live → d.ref.weak = false → ¬Served live d →
      o ∈ pool → Offers mode d o → (∀ e ∈ more, e ∈ demands mode [o] ∧ e.ref.weak = false) →
      (∀ e ∈ demands mode [o], e.ref.weak = false → Served (live ++ [o]) e ∨ e ∈ more ∨ ∀ x ∈ pool, ¬Offers mode e x) →
      Queued mode pool (live ++ [o]) (queue ++ more) result → Queued mode pool live (d :: queue) result

theorem Offers.answers {mode d o} (h : Offers mode d o) : ∃ x ∈ o.defs, Answers d x := by
  obtain ⟨_,x,row,hit,_⟩ := h
  exact ⟨x,row,hit⟩

open Classical in
/-- If the queue starts with every open demand, this is a run, so what is
known about runs holds for it. -/
theorem Queued.run {mode pool live queue result} (t : Queued mode pool live queue result)
    (covers : ∀ d ∈ demands mode live, d.ref.weak = false → Served live d ∨ d ∈ queue ∨ ∀ o ∈ pool, ¬Offers mode d o) :
    Run mode live (pool.filter (· ∉ live)) result := by
  induction t with
  | @done live =>
    refine .stop fun d ask hard o mem offer => ?_
    rcases covers d ask hard with h | h | h
    · exact h
    · cases h
    · exact (h o (List.mem_filter.mp mem).1 offer).elim
  | order same _ ih =>
    exact ih fun e ask hard => (covers e ask hard).imp id (Or.imp same.mem_iff.mp id)
  | @drop live d queue result why _ ih =>
    refine ih fun e ask hard => ?_
    rcases covers e ask hard with h | h | h
    · exact .inl h
    · rcases List.mem_cons.mp h with rfl | h
      · exact why.imp id .inr
      · exact .inr (.inl h)
    · exact .inr (.inr h)
  | @load live d queue o more result ask hard missing member offer _ all _ ih =>
    have fresh : o ∉ live := fun h => by
      obtain ⟨x,row,hit⟩ := offer.answers
      exact missing ⟨o,h,x,row,hit⟩
    refine .step ask ⟨hard,missing,offer⟩ (List.mem_filter.mpr ⟨member,by simpa using fresh⟩) (fun x => ?_) (ih fun e ask hard => ?_)
    · simp only [List.mem_filter,List.mem_append,List.mem_singleton,decide_eq_true_eq,not_or]
      by_cases same : x = o
      · subst same; simp [member,fresh]
      · simp [same]
    · obtain ⟨p,owner,one⟩ := demands_of.mp ask
      rcases List.mem_append.mp owner with h | h
      · rcases covers e (demands_of.mpr ⟨p,h,one⟩) hard with h | h | h
        · exact .inl (h.mono (by simp +contextual))
        · rcases List.mem_cons.mp h with rfl | h
          · obtain ⟨x,row,hit⟩ := offer.answers
            exact .inl ⟨o,by simp,x,row,hit⟩
          · exact .inr (.inl (by simp [h]))
        · exact .inr (.inr h)
      · cases List.mem_singleton.mp h
        rcases all e one hard with h | h | h
        · exact .inl h
        · exact .inr (.inl (by simp [h]))
        · exact .inr (.inr h)

/-- With one provider for each wanted name the queue loads what the
reference loads, whatever the order of the demands in it. -/
theorem Queued.same {i : Input} {queue result} (alone : Alone i.mode i.regular i.archive)
    (apart : ∀ o ∈ i.regular, o ∉ i.archive) (t : Queued i.mode i.archive i.regular queue result)
    (covers : ∀ d ∈ demands i.mode i.regular, d.ref.weak = false →
      Served i.regular d ∨ d ∈ queue ∨ ∀ o ∈ i.archive, ¬Offers i.mode d o) (o : Object) :
    o ∈ result ↔ o ∈ select i := by
  classical
  have run := t.run covers
  rw [List.filter_eq_self.mpr fun x h => by simpa using fun r => apart x r h] at run
  exact Run.same alone run o

/-- If the members also end up in archive order, they have the order of GNU ld. -/
theorem Queued.ordered {i : Input} {queue xs} (gnu : i.mode = .gnu) (alone : Alone i.mode i.regular i.archive)
    (once : i.archive.Nodup) (apart : ∀ o ∈ i.regular, o ∉ i.archive)
    (t : Queued i.mode i.archive i.regular queue (i.regular ++ xs))
    (covers : ∀ d ∈ demands i.mode i.regular, d.ref.weak = false →
      Served i.regular d ∨ d ∈ queue ∨ ∀ o ∈ i.archive, ¬Offers i.mode d o)
    (sorted : xs.Sublist i.archive) : select i = i.regular ++ xs := by
  classical
  have run := t.run covers
  rw [List.filter_eq_self.mpr fun x h => by simpa using fun r => apart x r h] at run
  exact Run.ordered gnu alone once run apart sorted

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
#print axioms Run.ordered
#print axioms Queued.same
#print axioms Queued.ordered
end LinkResolve
