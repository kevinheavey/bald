import SystemLinkLazy
import SystemLinkSelectProofs
import SystemLinkOfferProofs

/-! LLD's order of search. Every member enters for a missing name that it
supplies, and is the first one that offers the name. In the end, a name can only
be missing if nothing offers it, or if the group of its definition lost. -/
namespace SystemLink.Lazy
open Std
open SystemLink.Choosing
open CoreLink (Offer Demand Summary bind_ok)

private theorem mentions_le (x : Candidate) : (mentions x).length ≤ x.summary.demands.size := by
  unfold mentions
  rw [List.length_map,← Array.length_toList]
  exact List.length_filter_le _ _

/-- The demands of members that are not in the link. -/
private def owed (taken : Nat → Bool) : Nat → List Candidate → Nat
  | _, [] => 0
  | i, x::xs => (if taken i then 0 else x.summary.demands.size) + owed taken (i+1) xs

private theorem owed_le (taken : Nat → Bool) (i : Nat) (xs : List Candidate) : owed taken i xs ≤ (xs.map fun x => x.summary.demands.size).sum := by
  induction xs generalizing i with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have := ih (i+1)
    simp only [owed,List.map_cons,List.sum_cons]
    split <;> omega

private theorem owed_append (taken : Nat → Bool) (i : Nat) (xs : List Candidate) (x : Candidate) :
    owed taken i (xs++[x]) = owed taken i xs + if taken (i+xs.length) then 0 else x.summary.demands.size := by
  induction xs generalizing i with
  | nil => simp [owed]
  | cons y xs ih =>
    simp only [List.cons_append,owed,ih,List.length_cons,show i+1+xs.length = i+(xs.length+1) by omega]
    omega

private theorem owed_same {t u : Nat → Bool} {i : Nat} {xs : List Candidate} (same : ∀ j, i ≤ j → t j = u j) :
    owed t i xs = owed u i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have := ih (i := i+1) fun j h => same j (by omega)
    simp only [owed,same i (Nat.le_refl _),this]

private theorem owed_take {t u : Nat → Bool} {i k : Nat} {xs : List Candidate} {x : Candidate} (at_ : xs[k]? = some x) (free : t (i+k) = false)
    (now : ∀ j, u j = (t j || j == i+k)) : owed u i xs + x.summary.demands.size = owed t i xs := by
  induction xs generalizing i k with
  | nil => simp at at_
  | cons y xs ih =>
    cases k with
    | zero =>
      cases at_
      simp only [Nat.add_zero] at free now
      have rest : owed u (i+1) xs = owed t (i+1) xs := owed_same fun j h => by
        rw [now]; have : (j == i) = false := by simp; omega
        simp [this]
      simp only [owed,now i,free,beq_self_eq_true,Bool.or_true,ite_true,Bool.false_eq_true,ite_false,rest]
      omega
    | succ k =>
      have := ih (i := i+1) (k := k) (by simpa using at_) (by rw [← free]; congr 1; omega) (fun j => by rw [now]; congr 2; omega)
      have here : u i = t i := by
        rw [now]; have : (i == i+(k+1)) = false := by simp; 
        simp [this]
      simp only [owed,here]
      omega

/-- An archive lists some of the names that a member supplies: a definition `x@@V` only as `x`. -/
theorem listed_offers {x : Candidate} {n : String} (h : n ∈ x.listed) : ∃ o ∈ x.summary.offers, o.name = n := by
  cases x with
  | shared => cases h
  | object =>
    obtain ⟨o,ho,eq⟩ := List.mem_map.mp h
    exact ⟨o,Array.mem_toList_iff.mp (List.mem_filter.mp ho).1,eq⟩

/-- The first member that the archives list for a name. -/
def First (members : Array Candidate) (n : String) (i : Nat) : Prop :=
  (∃ x, members[i]? = some x ∧ n ∈ x.listed) ∧ ∀ j < i, ∀ x, members[j]? = some x → n ∉ x.listed

private theorem offers_fold (os : List String) (m : HashMap String Nat) (k : Nat) (n : String) :
    (os.foldl (fun m o => m.insertIfNew o k) m)[n]? = if n ∈ m then m[n]? else if n ∈ os then some k else none := by
  induction os generalizing m with
  | nil =>
    simp only [List.foldl_nil,List.not_mem_nil,ite_false]
    split
    · rfl
    · rename_i h; exact HashMap.getElem?_eq_none h
  | cons o os ih =>
    rw [List.foldl_cons,ih]
    by_cases h : n ∈ m
    · have : n ∈ m.insertIfNew o k := HashMap.mem_insertIfNew.mpr (.inr h)
      rw [ite_eq_left this,ite_eq_left h,HashMap.getElem?_insertIfNew]
      split
      · rename_i c; simp only [beq_iff_eq] at c; rw [c.1] at c; exact absurd h c.2
      · rfl
    · by_cases e : o = n
      · have : n ∈ m.insertIfNew o k := HashMap.mem_insertIfNew.mpr (.inl (by simp [e]))
        rw [ite_eq_left this,ite_eq_right h,HashMap.getElem?_insertIfNew]
        simp [e,h]
      · have : n ∉ m.insertIfNew o k := fun a => (HashMap.mem_insertIfNew.mp a).elim (fun b => e (by simpa using b)) h
        rw [ite_eq_right this,ite_eq_right h]
        simp [Ne.symm e]

variable {q : Request} {files : List Candidate}

/-- Names are looked for in turn. The first member that offers a missing name
enters at once, and the names that it mentions come next. -/
inductive Pulls : State → List String → State → Prop
  | done (s : State) : Pulls s [] s
  | pass {s t : State} {name : String} {names : List String} (none_ : s.offer name = none) (more : Pulls s names t) : Pulls s (name::names) t
  | take {s u t : State} {name : String} {names : List String} {i : Nat} {x : Candidate} (some_ : s.offer name = some (i,x))
      (loaded : s.load x = .ok u) (more : Pulls {u with taken := u.taken.insert i} (mentions x ++ names) t) : Pulls s (name::names) t

theorem Pulls.unique {s t u : State} {names : List String} (a : Pulls s names t) (b : Pulls s names u) : t = u := by
  induction a with
  | done => cases b; rfl
  | pass n _ ih =>
    cases b with
    | pass _ b => exact ih b
    | take m => rw [n] at m; cases m
  | take n l _ ih =>
    cases b with
    | pass m => rw [n] at m; cases m
    | take m k b => rw [n] at m; cases m; rw [l] at k; cases k; exact ih b

/-- Files are read in order. One that is wanted enters with all that it pulls,
and a member that is not wanted yet offers its names. -/
inductive Reads : State → List Candidate → State → Prop
  | done (s : State) : Reads s [] s
  | load {s u v t : State} {x : Candidate} {xs : List Candidate} (wanted : s.wants x = true) (loaded : s.load x = .ok u)
      (pulls : Pulls u (mentions x) v) (more : Reads v xs t) : Reads s (x::xs) t
  | offer {s u t : State} {x : Candidate} {xs : List Candidate} (unwanted : s.wants x = false) (kept : add 0 s x = .ok u)
      (more : Reads u xs t) : Reads s (x::xs) t

theorem Reads.unique {s t u : State} {xs : List Candidate} (a : Reads s xs t) (b : Reads s xs u) : t = u := by
  induction a with
  | done => cases b; rfl
  | load w l p _ ih =>
    cases b with
    | load _ k q b => rw [l] at k; cases k; cases p.unique q; exact ih b
    | offer v => rw [w] at v; cases v
  | offer w l _ ih =>
    cases b with
    | load v => rw [w] at v; cases v
    | offer _ k b => rw [l] at k; cases k; exact ih b

/-- LLD's order as rules: ask for the names of `-u`, read every file, then look for the roots. -/
def Rules (q : Request) (inputs : List Input) (c : Choosing) : Prop :=
  ∃ b e s t u, q.begin_ = .ok b ∧ b.table.need q.firstNeeds = .ok e ∧ Reads {chosen := {b with table := e}} (inputs.flatMap fun x => (x.pools q.supplied).flatten) s ∧ s.chosen.table.need q.needs = .ok t ∧
    Pulls {s with chosen := {s.chosen with table := t}} q.wanted u ∧ c = u.chosen

/-- The rules leave no choice. -/
theorem Rules.unique {q : Request} {inputs : List Input} {c d : Choosing} (a : Rules q inputs c) (b : Rules q inputs d) : c = d := by
  obtain ⟨b1,e1,s1,t1,u1,x1,f1,y1,z1,w1,rfl⟩ := a
  obtain ⟨b2,e2,s2,t2,u2,x2,f2,y2,z2,w2,rfl⟩ := b
  rw [x1] at x2; cases x2
  rw [f1] at f2; cases f2
  cases y1.unique y2
  rw [z1] at z2; cases z2
  rw [w1.unique w2]

/-- What holds of the search after the files `done`. The candidates `ms`
entered the link as `es`. -/
private structure Good (q : Request) (files : List Candidate) (needs : List Demand) (s : State) (es : List Entered) (ms done : List Candidate) : Prop where
  history : s.chosen.History q.base needs es
  settings : s.chosen.multiple = q.multiple ∧ s.chosen.machine = q.machine
  pairs : Pairs Enters ms es
  from_ : ∀ m ∈ ms, m ∈ files
  why : ∀ before e after, es = before ++ e::after → ∃ x ∈ files, Enters x e ∧ Reason q.base q.needs before x
  members : ∀ (i : Nat) (x : Candidate), s.members[i]? = some x → x ∈ files ∧ ∃ f, x = .object f false x.summary
  offers : ∀ (n : String) (i : Nat), s.offers[n]? = some i ↔ First s.members n i
  taken : ∀ (i : Nat), s.taken.contains i = true → ∃ x, s.members[i]? = some x ∧ x ∈ ms
  budget : owed s.taken.contains 0 s.members.toList ≤ (done.map fun x => x.summary.demands.size).sum
  seen : ∀ x ∈ done, ∀ f a t, x = .object f a t → x ∈ ms ∨ x ∈ s.members

/-- The names that are still to be looked for. -/
private def Pending (q : Request) (needs : List Demand) (s : State) (es : List Entered) (names : List String) : Prop :=
  ∀ n, Open q.base needs es n → ∀ i : Nat, s.offers[n]? = some i → s.taken.contains i = true ∨ n ∈ names

private theorem Pairs.snoc {r : α → β → Prop} {as : List α} {bs : List β} (h : Pairs r as bs) {a : α} {b : β} (last : r a b) :
    Pairs r (as++[a]) (bs++[b]) := by
  induction h with
  | nil => exact .cons last .nil
  | cons x _ ih => exact .cons x ih

private theorem open_more {base : Summary Claim} {needs more : List Demand} {es : List Entered} {n : String} (h : Open base needs es n) :
    Open base (needs++more) es n :=
  ⟨h.1,h.2.imp fun _ h => ⟨h.1.imp (List.mem_append_left _) id,h.2⟩⟩

private theorem reason_more {needs : List Demand} (sub : ∀ d ∈ needs, d ∈ q.needs) {es : List Entered} {x : Candidate}
    (h : Reason q.base needs es x) : Reason q.base q.needs es x := by
  have up : ∀ n, Open q.base needs es n → Open q.base q.needs es n := fun n h =>
    ⟨h.1,h.2.imp fun d h => ⟨h.1.imp (sub d) id,h.2⟩⟩
  cases x with
  | object => exact h.imp id fun ⟨o,a,b⟩ => ⟨o,a,up _ b⟩
  | shared => exact ⟨h.1,h.2.imp id fun ⟨o,a,b,c⟩ => ⟨o,a,up _ b,c.imp_left (Or.imp_left fun ⟨d,a,b⟩ => ⟨d,a.imp (sub d) id,b⟩)⟩⟩

/-- Loading a candidate adds only its own names to those that are open. -/
private theorem open_after {base : Summary Claim} {needs : List Demand} {es : List Entered} {x : Candidate} {e : Entered}
    (enters : Enters x e) (honest : x.Honest q.supplied) {n : String} (h : Open base needs (es++[e]) n) :
    Open base needs es n ∨ n ∈ mentions x := by
  obtain ⟨free,d,from_,name,pulls⟩ := h
  have free : ∀ s ∈ base :: es.map Entered.summary, ∀ o ∈ s.offers, o.name ≠ n := fun s hs => free s (by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact List.mem_cons_self
    · rw [List.map_append]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hs))
  rcases from_ with a | ⟨f,hf,a⟩
  · exact .inl ⟨free,d,.inl a,name,pulls⟩
  rcases List.mem_append.mp hf with hf | hf
  · exact .inl ⟨free,d,.inr ⟨f,hf,a⟩,name,pulls⟩
  cases List.mem_singleton.mp hf
  refine .inr (List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr ?_,pulls⟩,name⟩)
  cases x with
  | object g _ s =>
    cases e with
    | object g' t lost =>
      cases (show g = g' from enters)
      rw [show Candidate.summary (.object g _ s) = g.summary {} from honest]
      exact ((g.summary_exact {}).2 d).mpr (((g.summary_exact lost).2 d).mp a)
    | shared => cases enters
  | shared l _ s =>
    cases e with
    | object => cases enters
    | shared k t =>
      obtain ⟨rfl,rfl⟩ := enters
      exact a

private theorem load_good {needs : List Demand} {s t : State} {es : List Entered} {ms done : List Candidate} {x : Candidate}
    (h : Good q files needs s es ms done) (sub : ∀ d ∈ needs, d ∈ q.needs) (honest : ∀ x ∈ files, x.Honest q.supplied) (mem : x ∈ files)
    (why : Reason q.base needs es x) (ok : s.load x = .ok t) :
    ∃ e, Enters x e ∧ Good q files needs t (es++[e]) (ms++[x]) done ∧ t.members = s.members ∧ t.offers = s.offers ∧ t.taken = s.taken := by
  simp only [State.load,State.split_exact,bind_ok,pure,Except.pure,Except.ok.injEq] at ok
  obtain ⟨c,loaded,rfl⟩ := ok
  obtain ⟨e,enters,next,m1,m2⟩ := load_history h.history (honest x mem) loaded
  refine ⟨e,enters,⟨next,⟨m1.trans h.settings.1,m2.trans h.settings.2⟩,Pairs.snoc h.pairs enters,fun m hm => ?_,fun before f after eq => ?_,
    h.members,h.offers,fun i hi => ?_,h.budget,fun y hy f a t eq => ?_⟩,rfl,rfl,rfl⟩
  · rcases List.mem_append.mp hm with hm | hm
    · exact h.from_ m hm
    · cases List.mem_singleton.mp hm; exact mem
  · rcases CoreLink.snoc_split eq with ⟨rfl,rfl,rfl⟩ | ⟨rest,eq⟩
    · exact ⟨x,mem,enters,reason_more sub why⟩
    · exact h.why before f rest eq
  · obtain ⟨y,a,b⟩ := h.taken i hi
    exact ⟨y,a,List.mem_append_left _ b⟩
  · exact (h.seen y hy f a t eq).imp (List.mem_append_left _) id

private theorem pull_good {needs : List Demand} (sub : ∀ d ∈ needs, d ∈ q.needs) (honest : ∀ x ∈ files, x.Honest q.supplied) {done : List Candidate}
    {fuel : Nat} {s t : State} {es : List Entered} {ms : List Candidate} {names : List String}
    (h : Good q files needs s es ms done) (pending : Pending q needs s es names)
    (enough : names.length + owed s.taken.contains 0 s.members.toList ≤ fuel) (ok : pull fuel s names = .ok t) :
    ∃ more extra, Good q files needs t (es++more) (ms++extra) done ∧ Pending q needs t (es++more) [] ∧ Pulls s names t := by
  induction fuel generalizing s es ms names with
  | zero =>
    cases ok
    have : names = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    exact ⟨[],[],by simpa using h,by simpa using pending,.done _⟩
  | succ fuel ih =>
    cases names with
    | nil => cases ok; exact ⟨[],[],by simpa using h,by simpa using pending,.done _⟩
    | cons name names =>
      unfold pull at ok
      simp only [List.length_cons] at enough
      split at ok
      · rename_i none_
        have rest : Pending q needs s es names := by
          intro n hn i hi
          rcases pending n hn i hi with a | a
          · exact .inl a
          rcases List.mem_cons.mp a with rfl | a
          · left
            have missing := (h.history.open_iff n).mpr hn
            simp only [State.offer,missing,Bool.not_true,Bool.false_eq_true,ite_false,hi] at none_
            split at none_
            · assumption
            · obtain ⟨⟨x,hx,_⟩,_⟩ := (h.offers n i).mp hi
              simp [hx] at none_
          · exact .inr a
        obtain ⟨more,extra,a1,a2,a3⟩ := ih h rest (by omega) ok
        exact ⟨more,extra,a1,a2,.pass none_ a3⟩
      · rename_i i x some_
        obtain ⟨u,loaded,ok⟩ := bind_ok.mp ok
        have offered := some_
        unfold State.offer at some_
        split at some_
        · cases some_
        rename_i missing
        split at some_
        · cases some_
        rename_i k hk
        split at some_
        · cases some_
        rename_i free
        simp only [Option.map_eq_some_iff,Prod.mk.injEq] at some_
        obtain ⟨y,at_,rfl,rfl⟩ := some_
        have open_ := (h.history.open_iff name).mp (by simpa using missing)
        obtain ⟨⟨z,hz,named⟩,_⟩ := (h.offers name k).mp hk
        rw [at_] at hz; cases hz
        obtain ⟨o,ho,eq⟩ := listed_offers named
        obtain ⟨inside,f,object⟩ := h.members k y at_
        have why : Reason q.base needs es y := by rw [object]; exact .inr ⟨o,ho,eq ▸ open_⟩
        obtain ⟨e,enters,good,m1,m2,m3⟩ := load_good h sub honest inside why loaded
        have insert_ : ∀ j, (u.taken.insert k).contains j = (s.taken.contains j || j == k) := fun j => by
          rw [HashSet.contains_insert,m3,Bool.or_comm]
          congr 1
          rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,eq_comm]
        have paid := owed_take (i := 0) (t := s.taken.contains) (u := (u.taken.insert k).contains) (xs := s.members.toList)
          (by simpa using at_) (by simpa using free) (by simpa using insert_)
        have good' : Good q files needs {u with taken := u.taken.insert k} (es++[e]) (ms++[y]) done := by
          refine ⟨good.history,good.settings,good.pairs,good.from_,good.why,good.members,good.offers,fun j hj => ?_,?_,good.seen⟩
          · simp only [insert_,Bool.or_eq_true,beq_iff_eq] at hj
            rcases hj with hj | rfl
            · exact good.taken j (by rw [m3]; exact hj)
            · exact ⟨y,by simp only [m1]; exact at_,List.mem_append_right _ (List.mem_singleton_self _)⟩
          · have := h.budget
            simp only [m1]
            omega
        have pending' : Pending q needs {u with taken := u.taken.insert k} (es++[e]) (mentions y++names) := by
          intro n hn j hj
          simp only [m2] at hj
          simp only [insert_,Bool.or_eq_true,beq_iff_eq]
          rcases open_after enters (honest y inside) hn with old | new
          · rcases pending n old j hj with a | a
            · exact .inl (.inl a)
            rcases List.mem_cons.mp a with rfl | a
            · rw [hk] at hj; cases hj; exact .inl (.inr rfl)
            · exact .inr (List.mem_append_right _ a)
          · exact .inr (List.mem_append_left _ new)
        obtain ⟨more,extra,done_,left,rule⟩ := ih good' pending' (by
          have := mentions_le y
          simp only [List.length_append,m1]
          omega) ok
        exact ⟨e::more,y::extra,by simpa using done_,by simpa using left,.take offered loaded rule⟩

/-- What enters when it is read supplies a missing name, or comes in any case. -/
private theorem wants_reason {needs : List Demand} {s : State} {es : List Entered} (h : s.chosen.History q.base needs es) (x : Candidate)
    (wanted : s.wants x = true) : Reason q.base needs es x := by
  cases x with
  | shared => exact (h.wants_iff _).mp wanted
  | object f always summary =>
    simp only [State.wants,Bool.or_eq_true,List.any_eq_true,h.open_iff] at wanted
    refine wanted.imp id fun ⟨n,hn,open_⟩ => ?_
    obtain ⟨o,ho,eq⟩ := listed_offers hn
    exact ⟨o,ho,eq ▸ open_⟩

private theorem add_good {needs : List Demand} (sub : ∀ d ∈ needs, d ∈ q.needs) {fuel : Nat} (honest : ∀ x ∈ files, x.Honest q.supplied) {s t : State} {es : List Entered} {ms done : List Candidate} {x : Candidate}
    (h : Good q files needs s es ms done) (pending : Pending q needs s es []) (mem : x ∈ files)
    (enough : ((done++[x]).map fun x => x.summary.demands.size).sum ≤ fuel) (ok : add fuel s x = .ok t) :
    ∃ es' ms', Good q files needs t es' ms' (done++[x]) ∧ Pending q needs t es' [] ∧ ∀ {xs u}, Reads t xs u → Reads s (x::xs) u := by
  have sum : ((done++[x]).map fun x => x.summary.demands.size).sum = (done.map fun x => x.summary.demands.size).sum + x.summary.demands.size := by simp
  have grow : ∀ {t : State} {es ms}, Good q files needs t es ms done → (∀ f a s, x = .object f a s → x ∈ ms ∨ x ∈ t.members) →
      Good q files needs t es ms (done++[x]) := fun g new =>
    ⟨g.history,g.settings,g.pairs,g.from_,g.why,g.members,g.offers,g.taken,Nat.le_trans g.budget (by omega),fun y hy f a s eq => by
      rcases List.mem_append.mp hy with hy | hy
      · exact g.seen y hy f a s eq
      · cases List.mem_singleton.mp hy; exact new f a s eq⟩
  unfold add at ok
  split at ok
  · rename_i wanted
    obtain ⟨u,loaded,ok⟩ := bind_ok.mp ok
    obtain ⟨e,enters,good,m1,m2,m3⟩ := load_good h sub honest mem (wants_reason h.history x wanted) loaded
    have budget := h.budget
    obtain ⟨more,extra,good,left,rule⟩ := pull_good sub honest good (fun n hn j hj => (open_after enters (honest x mem) hn).imp
        (fun old => by rw [m3]; exact (pending n old j (m2 ▸ hj)).resolve_right (by simp)) id)
      (by have := mentions_le x; simp only [m1,m3]; omega) ok
    exact ⟨_,_,grow good fun _ _ _ _ => .inl (by simp),left,.load wanted loaded rule⟩
  rename_i unwanted
  have still : s.wants x = false := by simpa using unwanted
  have free : add 0 s x = .ok t := by unfold add; rw [ite_eq_right unwanted]; exact ok
  split at ok
  · cases ok
    exact ⟨es,ms,grow h fun f a s eq => by simp_all,pending,.offer still free⟩
  rename_i object
  cases ok
  cases x with
  | shared => exact absurd rfl (object _ _ _)
  | object f always summary =>
    have always_ : always = false := by
      cases always with
      | false => rfl
      | true => simp [State.wants] at still
    subst always_
    have no : ∀ n ∈ Candidate.listed (.object f false summary), ¬Open q.base needs es n := fun n hn open_ => by
      simp only [State.wants,Bool.false_or,List.any_eq_false] at still
      exact still n hn ((h.history.open_iff n).mpr open_)
    have at_ : ∀ i : Nat, (s.members.push (.object f false summary))[i]? = if i = s.members.size then some (.object f false summary) else s.members[i]? :=
      fun i => Array.getElem?_push
    generalize names : Candidate.listed (.object f false summary) = listed at no free ⊢
    have offers : ∀ n, (listed.foldl (init := s.offers) fun m name => m.insertIfNew name s.members.size)[n]? =
        if n ∈ s.offers then s.offers[n]? else if n ∈ listed then some s.members.size else none := fun n => offers_fold ..
    have old : ∀ n, n ∈ s.offers ↔ ∃ i, First s.members n i := fun n => by
      simp only [← h.offers]
      rw [← HashMap.isSome_getElem?_iff_mem,Option.isSome_iff_exists]
    have inside : ∀ n i, First s.members n i → i < s.members.size := fun n i ⟨⟨x,hx,_⟩,_⟩ => (Array.getElem?_eq_some_iff.mp hx).1
    refine ⟨es,ms,⟨h.history,h.settings,h.pairs,h.from_,h.why,fun i y hy => ?_,fun n i => ?_,fun i hi => ?_,?_,fun y hy g a t eq => ?_⟩,
      fun n hn i hi => ?_,.offer still free⟩
    · simp only [at_] at hy
      split at hy
      · cases hy; exact ⟨mem,f,rfl⟩
      · exact h.members i y hy
    · change (listed.foldl (init := s.offers) fun m name => m.insertIfNew name s.members.size)[n]? = some i ↔ First (s.members.push _) n i
      rw [offers]
      by_cases known : n ∈ s.offers
      · rw [ite_eq_left known,h.offers]
        constructor
        · intro first
          have lt := inside n i first
          exact ⟨by rw [at_,ite_eq_right (by omega)]; exact first.1,fun j hj x hx => first.2 j hj x (by rwa [at_,ite_eq_right (by omega)] at hx)⟩
        · intro first
          obtain ⟨k,hk⟩ := (old n).mp known
          have lt := inside n k hk
          have : i < s.members.size := by
            by_cases c : i < s.members.size
            · exact c
            · exfalso
              obtain ⟨⟨x,hx,named⟩,_⟩ := hk
              exact first.2 k (by omega) x (by rw [at_,ite_eq_right (by omega)]; exact hx) named
          exact ⟨by have := first.1; rwa [at_,ite_eq_right (by omega)] at this,
            fun j hj x hx => first.2 j hj x (by rw [at_,ite_eq_right (by omega)]; exact hx)⟩
      · rw [ite_eq_right known]
        have none_ : ∀ (j : Nat) (x : Candidate), s.members[j]? = some x → n ∉ x.listed := by
          intro j
          induction j using Nat.strongRecOn with
          | ind j ih =>
            intro x hx named
            exact known ((old n).mpr ⟨j,⟨x,hx,named⟩,fun k hk y hy => ih k hk y hy⟩)
        constructor
        · intro eq
          split at eq
          · rename_i has; cases eq
            exact ⟨⟨.object f false summary,by rw [at_,ite_eq_left rfl],names ▸ has⟩,fun j hj x hx => none_ j x (by rwa [at_,ite_eq_right (by omega)] at hx)⟩
          · cases eq
        · rintro ⟨⟨x,hx,named⟩,_⟩
          rw [at_] at hx
          split at hx
          · rename_i e; cases hx; rw [ite_eq_left (names ▸ named),e]
          · exact absurd named (none_ i x hx)
    · obtain ⟨y,hy,m⟩ := h.taken i hi
      have lt := (Array.getElem?_eq_some_iff.mp hy).1
      exact ⟨y,by simp only [at_]; rw [ite_eq_right (by omega)]; exact hy,m⟩
    · have := h.budget
      rw [Array.toList_push,owed_append,sum]
      change owed s.taken.contains 0 s.members.toList + _ ≤ _
      split <;> omega
    · rcases List.mem_append.mp hy with hy | hy
      · exact (h.seen y hy g a t eq).imp id fun m => Array.mem_push.mpr (.inl m)
      · cases List.mem_singleton.mp hy; exact .inr (Array.mem_push.mpr (.inr rfl))
    · change (listed.foldl (init := s.offers) fun m name => m.insertIfNew name s.members.size)[n]? = some i at hi
      rw [offers] at hi
      split at hi
      · exact pending n hn i hi
      · split at hi
        · rename_i has; exact absurd hn (no n has)
        · cases hi

private theorem adds_good {needs : List Demand} (sub : ∀ d ∈ needs, d ∈ q.needs) {fuel : Nat} (honest : ∀ x ∈ files, x.Honest q.supplied) {s t : State} {es : List Entered} {ms done rest : List Candidate}
    (h : Good q files needs s es ms done) (pending : Pending q needs s es []) (split : files = done++rest)
    (enough : (files.map fun x => x.summary.demands.size).sum ≤ fuel) (ok : rest.foldlM (add fuel) s = .ok t) :
    ∃ es' ms', Good q files needs t es' ms' files ∧ Pending q needs t es' [] ∧ Reads s rest t := by
  induction rest generalizing s es ms done with
  | nil => cases ok; rw [List.append_nil] at split; subst split; exact ⟨es,ms,h,pending,.done _⟩
  | cons x rest ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨u,one,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,good,left,rule⟩ := add_good sub honest h pending (by rw [split]; simp) (by
      rw [split] at enough
      simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil] at enough ⊢
      omega) one
    obtain ⟨es',ms',a1,a2,a3⟩ := ih good left (by rw [split]; simp) ok
    exact ⟨es',ms',a1,a2,rule a3⟩

/-- LLD's order chooses files from the command line, each for a reason. In the
end every name that is still missing, and that an archive lists for some member, is
also offered by a file of the link, whose group lost. -/
theorem pass_chooses {inputs : List Input} {c : Choosing} (ok : pass q inputs = .ok c) :
    ∃ es ms, q.Chooses inputs c es ∧ Rules q inputs c ∧ Pairs Enters ms es ∧ ∀ n, Open q.base q.needs es n →
      ∀ i ∈ inputs, ∀ f a s, i.Has q.supplied (.object f a s) → n ∈ Candidate.listed (.object f a s) → ∃ y ∈ ms, ∃ o ∈ y.summary.offers, o.name = n := by
  unfold pass at ok
  obtain ⟨b,begun,ok⟩ := bind_ok.mp ok
  obtain ⟨e,early,ok⟩ := bind_ok.mp ok
  obtain ⟨s,all,ok⟩ := bind_ok.mp ok
  obtain ⟨t,asked,ok⟩ := bind_ok.mp ok
  obtain ⟨u,last,ok⟩ := bind_ok.mp ok
  cases ok
  obtain ⟨start,m1,m2⟩ := Request.begin_history begun
  generalize hfiles : inputs.flatMap (fun x => (x.pools q.supplied).flatten) = files at all last
  have has : ∀ x, x ∈ files ↔ ∃ i ∈ inputs, i.Has q.supplied x := fun x => by
    rw [← hfiles,List.mem_flatMap]; simp only [Input.mem_pools]
  have honest : ∀ x ∈ files, x.Honest q.supplied := fun x hx => by
    obtain ⟨i,_,h⟩ := (has x).mp hx; exact h.honest
  have sub : ∀ d ∈ q.firstNeeds, d ∈ q.needs := fun d hd => by
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hd
    exact List.mem_map_of_mem (List.mem_filter.mp hn).1
  have first : Good q files q.firstNeeds {chosen := {b with table := e}} [] [] [] :=
    ⟨by simpa using start.need early,⟨m1,m2⟩,.nil,by simp,by simp,by simp,fun n i => by simp [First],by simp,by simp [owed],by simp⟩
  obtain ⟨es,ms,good,left,reads⟩ := adds_good (rest := files) sub honest first (fun n hn i hi => by simp at hi) rfl (by omega) all
  have good' : Good q files q.needs {s with chosen := {s.chosen with table := t}} es ms files :=
    ⟨(good.history.need (more := q.needs) asked).same fun d => by
        rw [List.mem_append]; exact ⟨fun h => h.elim (sub d) id,.inr⟩,good.settings,good.pairs,good.from_,good.why,good.members,good.offers,good.taken,
      good.budget,good.seen⟩
  obtain ⟨more,extra,done,closed,pulls⟩ := pull_good (fun _ h => h) honest good' (names := q.wanted) (fun n hn i hi => by
      obtain ⟨free,d,from_,name,pulls⟩ := hn
      rcases from_ with a | a
      · obtain ⟨m,hm,rfl⟩ := List.mem_map.mp a
        exact .inr (name ▸ hm)
      · exact .inl ((left n ⟨free,d,.inr a,name,pulls⟩ i hi).resolve_right (by simp)))
    (by have := good.budget; simp only; omega) last
  refine ⟨_,_,⟨done.history,done.settings,fun before e after eq => ?_⟩,⟨b,e,s,t,u,begun,early,by rw [hfiles]; exact reads,asked,pulls,rfl⟩,done.pairs,fun n hn i hi f a s h named => ?_⟩
  · obtain ⟨x,hx,enters,why⟩ := done.why before e after eq
    obtain ⟨i,hi,h⟩ := (has x).mp hx
    exact ⟨i,hi,x,h,enters,.inr why⟩
  · rcases done.seen _ ((has _).mpr ⟨i,hi,h⟩) f a s rfl with m | m
    · exact ⟨_,m,listed_offers named⟩
    · obtain ⟨j,hj⟩ := Array.getElem?_of_mem m
      -- The first member that offers it is in the link.
      have least : ∀ (j : Nat) (x : Candidate), u.members[j]? = some x → n ∈ x.listed → ∃ k, First u.members n k := by
        intro j
        induction j using Nat.strongRecOn with
        | ind j ih =>
          intro x hx has
          by_cases earlier : ∃ k < j, ∃ y, u.members[k]? = some y ∧ n ∈ y.listed
          · obtain ⟨k,lt,y,hy,h⟩ := earlier; exact ih k lt y hy h
          · exact ⟨j,⟨x,hx,has⟩,fun k lt y hy named => earlier ⟨k,lt,y,hy,named⟩⟩
      obtain ⟨k,hk⟩ := least j _ hj named
      obtain ⟨y,hy,m⟩ := done.taken k ((closed n hn k ((done.offers n k).mpr hk)).resolve_right (by simp))
      obtain ⟨⟨z,hz,offers⟩,_⟩ := hk
      rw [hy] at hz; cases hz
      exact ⟨y,m,listed_offers offers⟩

/-- A library that only --as-needed names stays if an object needs one of the
names that it supplies, in a first pass with every library, and may take it from there. -/
theorem needed_iff {r : Resolved} {lib : SharedFile} :
    needed r lib = true ↔ ∃ l, r.libraries.findIdx? (·.soname == lib.soname) = some l ∧
      ∃ g ∈ r.globals, (g.strong = true ∧ g.visibility = 0) ∧ ∃ s, g.owner = .shared l s := by
  unfold needed
  rw [Option.any_eq_true]
  refine exists_congr fun l => and_congr_right fun _ => ?_
  rw [Array.any_eq_true']
  refine exists_congr fun g => and_congr_right fun _ => ?_
  rw [Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq]
  refine and_congr_right fun _ => ?_
  cases g.owner with
  | shared n s =>
    simp only [beq_iff_eq,Owner.shared.injEq]
    exact ⟨fun e => ⟨s,e,rfl⟩,fun ⟨_,e,_⟩ => e⟩
  | _ => simp

/-- A link in LLD's order: the inputs `kept` and what the search chose from them. -/
theorem run_chooses {inputs : List Input} {out : Resolved × Option Scripted.Source} (ok : run q inputs = .ok out) :
    ∃ kept c es, kept.Sublist ((inputs.flatMap flatten).map fun | .shared lib _ => .shared lib false | x => x) ∧
      q.Chooses kept c es ∧ out = q.finish (q.collect c) := by
  unfold run at ok
  dsimp only at ok
  obtain ⟨a,one,ok⟩ := bind_ok.mp ok
  split at ok
  · cases ok
    obtain ⟨es,_,h,_,_⟩ := pass_chooses one
    exact ⟨_,a,es,List.Sublist.refl _,h,rfl⟩
  · obtain ⟨b,two,ok⟩ := bind_ok.mp ok
    cases ok
    obtain ⟨es,_,h,_,_⟩ := pass_chooses two
    exact ⟨_,b,es,List.filter_sublist,h,rfl⟩

end SystemLink.Lazy
