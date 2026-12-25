import CoreLinkSearch

/-! In which order a search looks at its candidates. The rules below leave no
choice, so a second search that keeps to them loads the same files. -/
namespace CoreLink.Search
variable {σ μ : Type} {x : Search σ μ}

/-- One look at each candidate in turn. It is loaded if it is wanted at that
moment, and otherwise passed over. The last argument says whether something new was asked for. -/
inductive Pass (x : Search σ μ) : σ → List (Look μ) → σ → List (Look μ) → Bool → Prop
  | done (s : σ) : Pass x s [] s [] false
  | take {s t u : σ} {l : Look μ} {ls rest : List (Look μ)} {more : Bool} (wanted : x.takes s l = true) (loaded : x.load s l.1 = .ok t)
      (next : Pass x t ls u rest more) : Pass x s (l::ls) u rest (x.grows s l.1 || more)
  | skip {s u : σ} {l : Look μ} {ls rest : List (Look μ)} {more : Bool} (unwanted : x.takes s l = false) (next : Pass x s ls u rest more) :
      Pass x s (l::ls) u ((l.1,l.2 ++ x.closed s l.1)::rest) more

/-- Passes over one pool, until one asks for nothing new. -/
inductive Exhausts (x : Search σ μ) : σ → List (Look μ) → σ → List μ → Bool → Prop
  | stop {s t : σ} {pool rest : List (Look μ)} {more : Bool} (pass : Pass x s pool t rest more) (last : more = true → pool.length ≤ rest.length) :
      Exhausts x s pool t (rest.map (·.1)) more
  | again {s t u : σ} {pool left : List (Look μ)} {rest : List μ} {more : Bool} (pass : Pass x s pool t left true) (less : left.length < pool.length)
      (next : Exhausts x t left u rest more) : Exhausts x s pool u rest true

/-- The pools of a group in turn. Each search starts without closed names. -/
inductive Rounds (x : Search σ μ) : σ → List (List μ) → σ → List (List μ) → Bool → Prop
  | done (s : σ) : Rounds x s [] s [] false
  | next {s t u : σ} {pool rest : List μ} {pools rests : List (List μ)} {a b : Bool} (first : Exhausts x s (pool.map (·,[])) t rest a)
      (others : Rounds x t pools u rests b) : Rounds x s (pool::pools) u (rest::rests) (a || b)

/-- Rounds over the pools of a group, until one asks for nothing new. -/
inductive Settles (x : Search σ μ) : σ → List (List μ) → σ → List (List μ) → Prop
  | stop {s t : σ} {pools rest : List (List μ)} {more : Bool} (round : Rounds x s pools t rest more) (last : more = true → 1 < pools.length → count pools ≤ count rest) :
      Settles x s pools t rest
  | again {s t u : σ} {pools left rest : List (List μ)} (round : Rounds x s pools t left true) (many : 1 < pools.length) (less : count left < count pools)
      (next : Settles x t left u rest) : Settles x s pools u rest

private theorem sweep_pass {s t : σ} {ls left out : List (Look μ)} {before after : Bool} :
    x.sweep s before ls left = .ok (t,out,after) ↔ ∃ rest more, out = left.reverse++rest ∧ after = (before || more) ∧ Pass x s ls t rest more := by
  induction ls generalizing s left before with
  | nil =>
    simp only [sweep,Except.ok.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩; exact ⟨[],false,by simp,by simp,.done _⟩
    · rintro ⟨rest,more,rfl,rfl,h⟩; cases h; simp
  | cons l ls ih =>
    unfold sweep
    split
    · rename_i w
      split
      · rename_i loaded
        rw [ih]
        constructor
        · rintro ⟨rest,more,e,g,p⟩; exact ⟨rest,_,e,by rw [g,Bool.or_assoc],.take w loaded p⟩
        · rintro ⟨rest,more,e,g,p⟩
          cases p with
          | take _ l' p => rw [loaded] at l'; cases l'; exact ⟨rest,_,e,by rw [g,Bool.or_assoc],p⟩
          | skip w' _ => simp [w] at w'
      · rename_i loaded
        constructor
        · intro h; cases h
        · rintro ⟨rest,_,_,_,p⟩
          cases p with
          | take _ l' _ => rw [loaded] at l'; cases l'
          | skip w' _ => simp [w] at w'
    · rename_i w
      have w : x.takes s l = false := by simpa using w
      rw [ih]
      constructor
      · rintro ⟨rest,more,e,g,p⟩; exact ⟨_,more,by rw [e,List.reverse_cons,List.append_assoc]; rfl,g,.skip w p⟩
      · rintro ⟨rest,more,e,g,p⟩
        cases p with
        | take w' _ _ => simp [w] at w'
        | skip _ p => exact ⟨_,more,by simp [e],g,p⟩

theorem pass_iff {s t : σ} {ls rest : List (Look μ)} {more : Bool} : x.sweep s false ls [] = .ok (t,rest,more) ↔ Pass x s ls t rest more := by
  rw [sweep_pass]
  constructor
  · rintro ⟨_,_,e,g,p⟩; simp only [List.reverse_nil,List.nil_append,Bool.false_or] at e g; rw [e,g]; exact p
  · exact fun p => ⟨rest,more,rfl,rfl,p⟩

theorem exhausts_iff {s t : σ} {pool : List (Look μ)} {rest : List μ} {more : Bool} : x.exhaust s pool = .ok (t,rest,more) ↔ Exhausts x s pool t rest more := by
  constructor
  · intro ok
    unfold exhaust at ok
    split at ok
    · cases ok
    · rename_i u left again swept
      have p := pass_iff.mp swept
      split at ok
      · rename_i go
        simp only [Bool.and_eq_true,decide_eq_true_eq] at go
        obtain ⟨rfl,less⟩ := go
        split at ok
        · cases ok
        · rename_i one; cases ok; exact .again p less (exhausts_iff.mp one)
      · rename_i no
        cases ok
        exact .stop p fun e => by subst e; simpa using no
  · intro h
    induction h with
    | stop p last =>
      unfold exhaust
      rw [pass_iff.mpr p]
      dsimp only
      rw [ite_eq_right]
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      rintro ⟨e,less⟩
      have := last e; omega
    | again p less _ ih =>
      unfold exhaust
      rw [pass_iff.mpr p]
      dsimp only
      rw [ite_eq_left (by simpa using less),ih]
termination_by pool.length
decreasing_by exact less

theorem rounds_iff {s t : σ} {pools rest : List (List μ)} {more : Bool} : x.round s pools = .ok (t,rest,more) ↔ Rounds x s pools t rest more := by
  induction pools generalizing s t rest more with
  | nil =>
    simp only [round,Except.ok.injEq,Prod.mk.injEq]
    exact ⟨by rintro ⟨rfl,rfl,rfl⟩; exact .done _,by intro h; cases h; simp⟩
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
      exact .next (exhausts_iff.mp one) (ih.mp others)
    · intro h
      cases h with
      | next one others => rw [exhausts_iff.mpr one]; simp only; rw [ih.mpr others]

/-- The search does what the rules say, and nothing else does. -/
theorem settles_iff {s t : σ} {pools rest : List (List μ)} : x.settle s pools = .ok (t,rest) ↔ Settles x s pools t rest := by
  constructor
  · intro ok
    unfold settle at ok
    split at ok
    · cases ok
    · rename_i u left again one
      have p := rounds_iff.mp one
      split at ok
      · rename_i go
        simp only [Bool.and_eq_true,decide_eq_true_eq] at go
        obtain ⟨⟨rfl,many⟩,less⟩ := go
        exact .again p many less (settles_iff.mp ok)
      · rename_i no
        cases ok
        exact .stop p fun e many => by subst e; simpa [many] using no
  · intro h
    induction h with
    | stop p last =>
      unfold settle
      rw [rounds_iff.mpr p]
      dsimp only
      rw [ite_eq_right]
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      rintro ⟨⟨e,many⟩,less⟩
      have := last e many; omega
    | again p many less _ ih =>
      unfold settle
      rw [rounds_iff.mpr p]
      dsimp only
      rw [ite_eq_left (by simpa using ⟨many,less⟩)]; exact ih
termination_by count pools
decreasing_by exact less

/-- Only a loaded candidate can ask for something new, so there are fewer left then. -/
theorem Pass.fewer {s t : σ} {ls rest : List (Look μ)} {more : Bool} (h : Pass x s ls t rest more) :
    rest.length ≤ ls.length ∧ (more = true → rest.length < ls.length) := by
  induction h with
  | done => simp
  | take _ _ _ ih => simp only [List.length_cons]; omega
  | skip _ _ ih => simp only [List.length_cons]; exact ⟨by omega,fun e => by have := ih.2 e; omega⟩

theorem Exhausts.fewer {s t : σ} {pool : List (Look μ)} {rest : List μ} {more : Bool} (h : Exhausts x s pool t rest more) :
    rest.length ≤ pool.length ∧ (more = true → rest.length < pool.length) := by
  induction h with
  | stop pass _ => simpa using pass.fewer
  | again _ less _ ih => omega

theorem Rounds.fewer {s t : σ} {pools rest : List (List μ)} {more : Bool} (h : Rounds x s pools t rest more) :
    count rest ≤ count pools ∧ (more = true → count rest < count pools) := by
  induction h with
  | done => simp
  | @next _ _ _ _ _ _ _ a b first _ ih =>
    have := first.fewer
    simp only [count,List.map_cons,List.sum_cons,List.length_map] at *
    refine ⟨by omega,fun e => ?_⟩
    rcases Bool.or_eq_true _ _ ▸ e with e | e
    · have := this.2 e; omega
    · have := ih.2 e; omega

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
  | skip {s u : σ} {m : μ} {vs : List (μ × Bool)} (unwanted : x.wants s m = false ∨ ∃ closed, x.stale closed s m = true) (more : Visits x s vs u) :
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

private theorem Pass.looks {s t : σ} {ls rest : List (Look μ)} {more : Bool} (h : Pass x s ls t rest more) :
    ∃ vs, Looks x s (ls.map (·.1)) t (rest.map (·.1)) vs := by
  induction h with
  | done => exact ⟨[],.done _,by simp [taken],by simp,by simp⟩
  | take w l _ ih =>
    obtain ⟨vs,v,p,m,r⟩ := ih
    refine ⟨(_,true)::vs,.take (Bool.and_eq_true_iff.mp w).1 l v,?_,?_,?_⟩
    · simpa [taken] using p
    · simp only [List.map_cons,List.mem_cons,forall_eq_or_imp]; exact ⟨.inl trivial,fun v h => .inr (m v h)⟩
    · exact fun n h => List.mem_cons_of_mem _ (r n h)
  | @skip s u l ls rest more w _ ih =>
    obtain ⟨vs,v,p,m,r⟩ := ih
    refine ⟨(l.1,false)::vs,.skip ?_ v,?_,?_,?_⟩
    · unfold takes at w
      cases e : x.wants s l.1 with
      | false => exact .inl rfl
      | true => exact .inr ⟨l.2,by simpa [e] using w⟩
    · have : taken ((l.1,false)::vs) = taken vs := by simp [taken]
      rw [this]
      exact List.perm_middle.trans (p.cons _)
    · simp only [List.map_cons,List.mem_cons,forall_eq_or_imp]; exact ⟨.inl trivial,fun v h => .inr (m v h)⟩
    · simp only [List.map_cons,List.mem_cons,forall_eq_or_imp]; exact ⟨.inl trivial,fun n h => .inr (r n h)⟩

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

private theorem Exhausts.looks {s t : σ} {pool : List (Look μ)} {rest : List μ} {more : Bool} (h : Exhausts x s pool t rest more) :
    ∃ vs, Looks x s (pool.map (·.1)) t rest vs := by
  induction h with
  | stop p _ => exact p.looks
  | again p _ _ ih => obtain ⟨vs,l⟩ := p.looks; obtain ⟨ws,k⟩ := ih; exact ⟨_,l.trans k⟩

private theorem swap (a b c d : List μ) : ((a++b)++(c++d)).Perm ((a++c)++(b++d)) := by
  simp only [List.append_assoc]
  refine List.Perm.append_left a ?_
  rw [← List.append_assoc,← List.append_assoc c]
  exact List.perm_append_comm.append_right d

private theorem Rounds.looks {s t : σ} {pools rest : List (List μ)} {more : Bool} (h : Rounds x s pools t rest more) :
    ∃ vs, Looks x s pools.flatten t rest.flatten vs := by
  induction h with
  | done => exact ⟨[],.done _,by simp [taken],by simp,by simp⟩
  | next one _ ih =>
    obtain ⟨vs,l⟩ := one.looks
    rw [List.map_map,show (((·.1) : Look μ → μ) ∘ fun m => (m,[])) = id from rfl,List.map_id] at l
    obtain ⟨va,pa,ma,ra⟩ := l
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
  | again p _ _ _ ih => obtain ⟨vs,l⟩ := p.looks; obtain ⟨ws,k⟩ := ih; exact ⟨_,l.trans k⟩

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
theorem run_single (s : σ) (m : μ) (fresh : x.wants s m = true → x.stale [] s m = false) :
    x.run s [[[m]]] = if x.wants s m then x.load s m else .ok s := by
  have none_ : ∀ t, x.exhaust t [] = .ok (t,[],false) := fun t => by unfold exhaust; simp [sweep]
  have one : x.settle s [[m]] = if x.wants s m then (x.load s m).map (·,[[]]) else .ok (s,[[m]]) := by
    by_cases w : x.wants s m = true
    · have goes : x.takes s (m,[]) = true := by simp [takes,w,fresh w]
      rw [ite_eq_left w]
      cases l : x.load s m with
      | error e =>
        have : x.exhaust s [(m,[])] = .error e := by unfold exhaust; simp [sweep,goes,l]
        unfold settle; simp [round,this,Except.map]
      | ok t =>
        have : ∃ more, x.exhaust s [(m,[])] = .ok (t,[],more) := by
          unfold exhaust
          cases g : x.grows s m <;> simp [sweep,goes,l,g,none_]
        obtain ⟨more,this⟩ := this
        unfold settle
        cases more <;> simp [round,this,Except.map,count]
    · have no : x.takes s (m,[]) = false := by simp [takes,w]
      have : x.exhaust s [(m,[])] = .ok (s,[m],false) := by unfold exhaust; simp [sweep,no]
      rw [ite_eq_right w]
      unfold settle; simp [round,this]
  simp only [run,List.foldlM_cons,List.foldlM_nil,one]
  split
  · cases x.load s m <;> rfl
  · rfl

end CoreLink.Search
