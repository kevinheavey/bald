import CoreLinkSearch

/-! In which order a search looks at its candidates. The rules below leave no
choice, so a second search that keeps to them loads the same files. -/
namespace CoreLink.Search
variable {σ μ : Type} {x : Search σ μ}

/-- One look at each candidate in turn. It is loaded if it is wanted at that
moment, and otherwise passed over. -/
inductive Pass (x : Search σ μ) : σ → List μ → σ → List μ → Prop
  | done (s : σ) : Pass x s [] s []
  | take {s t u : σ} {m : μ} {ms rest : List μ} (wanted : x.wants s m = true) (loaded : x.load s m = .ok t)
      (more : Pass x t ms u rest) : Pass x s (m::ms) u rest
  | skip {s u : σ} {m : μ} {ms rest : List μ} (unwanted : x.wants s m = false) (more : Pass x s ms u rest) :
      Pass x s (m::ms) u (m::rest)

/-- Passes over one pool, the last of which loads nothing. -/
inductive Exhausts (x : Search σ μ) : σ → List μ → σ → List μ → Prop
  | stop {s t : σ} {pool rest : List μ} (pass : Pass x s pool t rest) (same : pool.length ≤ rest.length) : Exhausts x s pool t rest
  | again {s t u : σ} {pool left rest : List μ} (pass : Pass x s pool t left) (less : left.length < pool.length)
      (more : Exhausts x t left u rest) : Exhausts x s pool u rest

inductive Rounds (x : Search σ μ) : σ → List (List μ) → σ → List (List μ) → Prop
  | done (s : σ) : Rounds x s [] s []
  | more {s t u : σ} {pool rest : List μ} {pools rests : List (List μ)} (first : Exhausts x s pool t rest)
      (others : Rounds x t pools u rests) : Rounds x s (pool::pools) u (rest::rests)

/-- Rounds over the pools of a group, the last of which loads nothing. -/
inductive Settles (x : Search σ μ) : σ → List (List μ) → σ → List (List μ) → Prop
  | stop {s t : σ} {pools rest : List (List μ)} (round : Rounds x s pools t rest) (same : count pools ≤ count rest) : Settles x s pools t rest
  | again {s t u : σ} {pools left rest : List (List μ)} (round : Rounds x s pools t left) (less : count left < count pools)
      (more : Settles x t left u rest) : Settles x s pools u rest

private theorem sweep_pass {s t : σ} {ms left out : List μ} :
    x.sweep s ms left = .ok (t,out) ↔ ∃ rest, out = left.reverse++rest ∧ Pass x s ms t rest := by
  induction ms generalizing s left with
  | nil =>
    simp only [sweep,Except.ok.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨[],by simp,.done _⟩
    · rintro ⟨rest,rfl,h⟩; cases h; simp
  | cons m ms ih =>
    unfold sweep
    split
    · rename_i w
      split
      · rename_i l
        rw [ih]
        constructor
        · rintro ⟨rest,e,p⟩; exact ⟨rest,e,.take w l p⟩
        · rintro ⟨rest,e,p⟩
          cases p with
          | take _ l' p => rw [l] at l'; cases l'; exact ⟨rest,e,p⟩
          | skip w' _ => simp [w] at w'
      · rename_i l
        constructor
        · intro h; cases h
        · rintro ⟨rest,_,p⟩
          cases p with
          | take _ l' _ => rw [l] at l'; cases l'
          | skip w' _ => simp [w] at w'
    · rename_i w
      have w : x.wants s m = false := by simpa using w
      rw [ih]
      constructor
      · rintro ⟨rest,e,p⟩; exact ⟨m::rest,by simp [e],.skip w p⟩
      · rintro ⟨rest,e,p⟩
        cases p with
        | take w' _ _ => simp [w] at w'
        | skip _ p => exact ⟨_,by simp [e],p⟩

theorem pass_iff {s t : σ} {ms rest : List μ} : x.sweep s ms [] = .ok (t,rest) ↔ Pass x s ms t rest := by
  rw [sweep_pass]; simp

theorem exhausts_iff {s t : σ} {pool rest : List μ} : x.exhaust s pool = .ok (t,rest) ↔ Exhausts x s pool t rest := by
  constructor
  · intro ok
    unfold exhaust at ok
    split at ok
    · cases ok
    · rename_i u left swept
      have p := pass_iff.mp swept
      split at ok
      · rename_i less; exact .again p less (exhausts_iff.mp ok)
      · cases ok; exact .stop p (by omega)
  · intro h
    induction h with
    | stop p same => unfold exhaust; rw [pass_iff.mpr p]; simp only; rw [ite_eq_right (by omega)]
    | again p less _ ih => unfold exhaust; rw [pass_iff.mpr p]; simp only; rw [ite_eq_left less]; exact ih
termination_by pool.length

theorem rounds_iff {s t : σ} {pools rest : List (List μ)} : x.round s pools = .ok (t,rest) ↔ Rounds x s pools t rest := by
  induction pools generalizing s t rest with
  | nil =>
    simp only [round,Except.ok.injEq,Prod.mk.injEq]
    exact ⟨by rintro ⟨rfl,rfl⟩; exact .done _,by intro h; cases h; simp⟩
  | cons pool pools ih =>
    unfold round
    constructor
    · intro ok
      split at ok
      · cases ok
      rename_i one
      split at ok
      · cases ok
      rename_i others
      cases ok
      exact .more (exhausts_iff.mp one) (ih.mp others)
    · intro h
      cases h with
      | more one others => rw [exhausts_iff.mpr one]; simp only; rw [ih.mpr others]

/-- The search does what the rules say, and nothing else does. -/
theorem settles_iff {s t : σ} {pools rest : List (List μ)} : x.settle s pools = .ok (t,rest) ↔ Settles x s pools t rest := by
  constructor
  · intro ok
    unfold settle at ok
    split at ok
    · cases ok
    · rename_i u left one
      have p := rounds_iff.mp one
      split at ok
      · rename_i less; exact .again p less (settles_iff.mp ok)
      · cases ok; exact .stop p (by omega)
  · intro h
    induction h with
    | stop p same => unfold settle; rw [rounds_iff.mpr p]; simp only; rw [ite_eq_right (by omega)]
    | again p less _ ih => unfold settle; rw [rounds_iff.mpr p]; simp only; rw [ite_eq_left less]; exact ih
termination_by count pools

theorem Settles.unique {s t u : σ} {pools rest left : List (List μ)} (a : Settles x s pools t rest) (b : Settles x s pools u left) :
    t = u ∧ rest = left := by
  have := (settles_iff.mpr a).symm.trans (settles_iff.mpr b)
  simpa using this

/-! ## Every look -/

/-- Each look at a candidate, and whether it was loaded. -/
inductive Visits (x : Search σ μ) : σ → List (μ × Bool) → σ → Prop
  | done (s : σ) : Visits x s [] s
  | take {s t u : σ} {m : μ} {vs : List (μ × Bool)} (wanted : x.wants s m = true) (loaded : x.load s m = .ok t)
      (more : Visits x t vs u) : Visits x s ((m,true)::vs) u
  | skip {s u : σ} {m : μ} {vs : List (μ × Bool)} (unwanted : x.wants s m = false) (more : Visits x s vs u) :
      Visits x s ((m,false)::vs) u

/-- The candidates that were loaded. -/
def taken (vs : List (μ × Bool)) : List μ := (vs.filter (·.2)).map (·.1)

@[simp] theorem taken_append (vs ws : List (μ × Bool)) : taken (vs++ws) = taken vs ++ taken ws := by simp [taken]

theorem Visits.trans {s t u : σ} {vs ws : List (μ × Bool)} (a : Visits x s vs t) (b : Visits x t ws u) :
    Visits x s (vs++ws) u := by
  induction a with
  | done => exact b
  | take w l _ ih => exact .take w l (ih b)
  | skip w _ ih => exact .skip w (ih b)

theorem Visits.loads {s t : σ} {vs : List (μ × Bool)} (h : Visits x s vs t) : x.Loads s (taken vs) t := by
  induction h with
  | done => exact .none _
  | take w l _ ih => exact .more w l ih
  | skip _ _ ih => exact ih

/-- What a finished search looked at: only its candidates, of which it loaded
some and left the rest. -/
def Looks (x : Search σ μ) (s : σ) (ms : List μ) (t : σ) (rest : List μ) (vs : List (μ × Bool)) : Prop :=
  Visits x s vs t ∧ (taken vs++rest).Perm ms ∧ (∀ v ∈ vs, v.1 ∈ ms) ∧ ∀ m ∈ rest, (m,false) ∈ vs

private theorem Pass.looks {s t : σ} {ms rest : List μ} (h : Pass x s ms t rest) :
    ∃ vs, vs.map (·.1) = ms ∧ Looks x s ms t rest vs := by
  induction h with
  | done => exact ⟨[],rfl,.done _,by simp [taken],by simp,by simp⟩
  | take w l _ ih =>
    obtain ⟨vs,e,v,p,m,r⟩ := ih
    refine ⟨(_,true)::vs,by simp [e],.take w l v,?_,?_,?_⟩
    · simpa [taken] using p
    · simp only [List.mem_cons,forall_eq_or_imp]; exact ⟨.inl trivial,fun v h => .inr (m v h)⟩
    · exact fun n h => List.mem_cons_of_mem _ (r n h)
  | @skip s u m₀ ms rest w _ ih =>
    obtain ⟨vs,e,v,p,m,r⟩ := ih
    refine ⟨(_,false)::vs,by simp [e],.skip w v,?_,?_,?_⟩
    · have : taken ((m₀,false)::vs) = taken vs := by simp [taken]
      rw [this]
      exact List.perm_middle.trans (p.cons _)
    · simp only [List.mem_cons,forall_eq_or_imp]; exact ⟨.inl trivial,fun v h => .inr (m v h)⟩
    · simp only [List.mem_cons,forall_eq_or_imp]; exact ⟨.inl trivial,fun n h => .inr (r n h)⟩

private theorem Looks.trans {s t u : σ} {ms left rest : List μ} {vs ws : List (μ × Bool)} (a : Looks x s ms t left vs)
    (b : Looks x t left u rest ws) : Looks x s ms u rest (vs++ws) := by
  obtain ⟨va,pa,ma,_⟩ := a
  obtain ⟨vb,pb,mb,rb⟩ := b
  refine ⟨va.trans vb,?_,?_,fun m h => List.mem_append_right _ (rb m h)⟩
  · rw [taken_append,List.append_assoc]; exact (pb.append_left _).trans pa
  · intro v h
    rcases List.mem_append.mp h with h | h
    · exact ma v h
    · exact pa.subset (List.mem_append_right _ (mb v h))

private theorem Exhausts.looks {s t : σ} {pool rest : List μ} (h : Exhausts x s pool t rest) : ∃ vs, Looks x s pool t rest vs := by
  induction h with
  | stop p _ => obtain ⟨vs,_,l⟩ := p.looks; exact ⟨vs,l⟩
  | again p _ _ ih => obtain ⟨vs,_,l⟩ := p.looks; obtain ⟨ws,k⟩ := ih; exact ⟨_,l.trans k⟩

private theorem swap (a b c d : List μ) : ((a++b)++(c++d)).Perm ((a++c)++(b++d)) := by
  simp only [List.append_assoc]
  refine List.Perm.append_left a ?_
  rw [← List.append_assoc,← List.append_assoc c]
  exact List.perm_append_comm.append_right d

private theorem Rounds.looks {s t : σ} {pools rest : List (List μ)} (h : Rounds x s pools t rest) :
    ∃ vs, Looks x s pools.flatten t rest.flatten vs := by
  induction h with
  | done => exact ⟨[],.done _,by simp [taken],by simp,by simp⟩
  | more one _ ih =>
    obtain ⟨vs,va,pa,ma,ra⟩ := one.looks
    obtain ⟨ws,vb,pb,mb,rb⟩ := ih
    refine ⟨vs++ws,va.trans vb,?_,?_,?_⟩
    · rw [taken_append,List.flatten_cons,List.flatten_cons]; exact (swap _ _ _ _).trans (pa.append pb)
    · intro v h
      rw [List.flatten_cons]
      exact List.mem_append.mpr ((List.mem_append.mp h).imp (ma v) (mb v))
    · intro m h
      rw [List.flatten_cons] at h
      exact List.mem_append.mpr ((List.mem_append.mp h).imp (ra m) (rb m))

theorem Settles.looks {s t : σ} {pools rest : List (List μ)} (h : Settles x s pools t rest) :
    ∃ vs, Looks x s pools.flatten t rest.flatten vs := by
  induction h with
  | stop p _ => exact p.looks
  | again p _ _ ih => obtain ⟨vs,l⟩ := p.looks; obtain ⟨ws,k⟩ := ih; exact ⟨_,l.trans k⟩

/-- One list of looks for each group of the command line, in its order. What a
group leaves was looked at and not wanted. -/
inductive Parts : List (List (μ × Bool)) → List (List (List μ)) → Prop
  | nil : Parts [] []
  | cons {vs : List (μ × Bool)} {g : List (List μ)} {rest : List μ} {parts : List (List (μ × Bool))} {groups : List (List (List μ))}
      (perm : (taken vs++rest).Perm g.flatten) (left : ∀ m ∈ rest, (m,false) ∈ vs) (within : ∀ v ∈ vs, v.1 ∈ g.flatten)
      (more : Parts parts groups) : Parts (vs::parts) (g::groups)

theorem run_visits {s t : σ} {groups : List (List (List μ))} (ok : x.run s groups = .ok t) :
    ∃ parts : List (List (μ × Bool)), Visits x s parts.flatten t ∧ Parts parts groups := by
  induction groups generalizing s with
  | nil => cases ok; exact ⟨[],.done _,.nil⟩
  | cons pools groups ih =>
    simp only [run,List.foldlM_cons,bind_ok,pure,Except.pure,Except.ok.injEq] at ok
    obtain ⟨_,⟨⟨u,left⟩,one,rfl⟩,ok⟩ := ok
    obtain ⟨vs,v,p,m,r⟩ := (settles_iff.mp one).looks
    obtain ⟨parts,w,all⟩ := ih ok
    exact ⟨vs::parts,by rw [List.flatten_cons]; exact v.trans w,.cons p r m all⟩

theorem Parts.within {parts : List (List (μ × Bool))} {groups : List (List (List μ))} (h : Parts parts groups) :
    ∀ v ∈ parts.flatten, ∃ g ∈ groups, v.1 ∈ g.flatten := by
  induction h with
  | nil => simp
  | cons _ _ within _ ih =>
    intro v hv
    rcases List.mem_append.mp (by simpa only [List.flatten_cons] using hv) with hv | hv
    · exact ⟨_,List.mem_cons_self,within v hv⟩
    · obtain ⟨g,hg,m⟩ := ih v hv; exact ⟨g,List.mem_cons_of_mem _ hg,m⟩

/-- Every candidate was loaded, or looked at and not wanted. -/
theorem Parts.all {parts : List (List (μ × Bool))} {groups : List (List (List μ))} (h : Parts parts groups) :
    ∀ g ∈ groups, ∀ m ∈ g.flatten, (m,true) ∈ parts.flatten ∨ (m,false) ∈ parts.flatten := by
  induction h with
  | nil => simp
  | cons perm left _ _ ih =>
    intro g hg m hm
    simp only [List.flatten_cons,List.mem_append]
    rcases List.mem_cons.mp hg with rfl | hg
    · rcases List.mem_append.mp (perm.symm.subset hm) with h | h
      · obtain ⟨⟨n,b⟩,hv,rfl⟩ := List.mem_map.mp h
        obtain ⟨hv,hb⟩ := List.mem_filter.mp hv
        simp only at hb; subst hb
        exact .inl (.inl hv)
      · exact .inr (.inl (left m h))
    · exact (ih g hg m hm).imp .inr .inr

/-- If no group has more than one candidate of a kind, those of that kind are
loaded in the order of the command line. -/
theorem Parts.ordered {parts : List (List (μ × Bool))} {groups : List (List (List μ))} (h : Parts parts groups) (p : μ → Bool)
    (few : ∀ g ∈ groups, (g.flatten.filter p).length ≤ 1) :
    ((taken parts.flatten).filter p).Sublist ((groups.map List.flatten).flatten.filter p) := by
  induction h with
  | nil => simp [taken]
  | @cons vs g rest parts groups perm _ _ _ ih =>
    simp only [List.flatten_cons,taken_append,List.filter_append,List.map_cons]
    refine List.Sublist.append ?_ (ih fun g h => few g (List.mem_cons_of_mem _ h))
    have perm := perm.filter p
    rw [List.filter_append] at perm
    have len := perm.length_eq
    have small := few g List.mem_cons_self
    rw [List.length_append] at len
    cases h : (taken vs).filter p with
    | nil => simp
    | cons a as =>
      rw [h] at perm len
      have : as = [] ∧ rest.filter p = [] := by
        constructor <;> apply List.length_eq_zero_iff.mp <;> simp only [List.length_cons] at len <;> omega
      rw [this.1,this.2,List.append_nil] at perm
      rw [this.1,List.perm_singleton.mp perm.symm]
      exact List.Sublist.refl _

theorem run_append (s : σ) (a b : List (List (List μ))) : x.run s (a++b) = x.run s a >>= fun t => x.run t b := by
  simp [run,List.foldlM_append]

/-- A file outside groups and archives is looked at once. -/
theorem run_single (s : σ) (m : μ) : x.run s [[[m]]] = if x.wants s m then x.load s m else .ok s := by
  have empty : ∀ t, x.settle t [[]] = .ok (t,[[]]) := fun t => by simp [settle,round,exhaust,sweep,count]
  have one : x.settle s [[m]] = if x.wants s m then (x.load s m).map (·,[[]]) else .ok (s,[[m]]) := by
    unfold settle round exhaust
    by_cases w : x.wants s m = true
    · cases l : x.load s m with
      | error e => simp [sweep,w,l,Except.map]
      | ok t =>
        have done : x.exhaust t [] = .ok (t,[]) := by simp [exhaust,sweep]
        simp [sweep,w,l,Except.map,round,done,count,empty]
    · simp [sweep,w,round,count]
  simp only [run,List.foldlM_cons,List.foldlM_nil,one]
  split
  · cases x.load s m <;> rfl
  · rfl

end CoreLink.Search
