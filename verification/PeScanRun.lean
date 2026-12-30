import PeScan

/-! `CoreLink.Search.run` loads what `Passes` says, for looks that go through each group in rounds, and through each library in sweeps. -/
namespace PeScan
open CoreLink

variable {σ μ : Type} {x : Search σ μ}

/-- `Gone s m`: file `m` has been loaded and is never wanted again. -/
structure Leaves (x : Search σ μ) (Gone : σ → μ → Prop) : Prop where
  load : ∀ {s u m}, x.load s m = .ok u → Gone u m
  stay : ∀ {s u m m'}, Gone s m → x.load s m' = .ok u → Gone u m
  no : ∀ {s m}, Gone s m → x.wants s m = false

/-- The file of each look. -/
def spot (groups : List (List (List μ))) (t : Look) (m : μ) : Prop :=
  ∃ g p, groups[t.unit]? = some g ∧ g[t.shelf]? = some p ∧ p[t.row]? = some m

theorem spot_one {groups : List (List (List μ))} (t : Look) (m n : μ) (h : spot groups t m) (k : spot groups t n) : m = n := by
  obtain ⟨g,p,h1,h2,h3⟩ := h
  obtain ⟨g',p',k1,k2,k3⟩ := k
  rw [h1] at k1; cases k1
  rw [h2] at k2; cases k2
  rw [h3] at k3; exact Option.some.inj k3

/-- Without the files that are gone, `rows` is `rest`. -/
inductive Cut (Gone : σ → μ → Prop) (s : σ) : List μ → List μ → Prop
  | nil : Cut Gone s [] []
  | keep {m rows rest} (h : Cut Gone s rows rest) : Cut Gone s (m::rows) (m::rest)
  | gone {m rows rest} (g : Gone s m) (h : Cut Gone s rows rest) : Cut Gone s (m::rows) rest

variable {Gone : σ → μ → Prop}

theorem Cut.all (s : σ) : ∀ rows : List μ, Cut Gone s rows rows
  | [] => .nil
  | _::rows => .keep (.all s rows)

theorem Cut.up {s u : σ} (h : ∀ m, Gone s m → Gone u m) {rows rest : List μ} (c : Cut Gone s rows rest) : Cut Gone u rows rest := by
  induction c with
  | nil => exact .nil
  | keep _ ih => exact .keep ih
  | gone g _ ih => exact .gone (h _ g) ih

theorem Passes.stay (l : Leaves x Gone) {at_ : Look → μ → Prop} {P : Look → Prop} {s u : σ} {ms : List μ} (h : Passes x at_ P s ms u) :
    ∀ m, Gone s m → Gone u m := by
  induction h with
  | quiet => exact fun _ => id
  | load _ _ _ _ loaded _ _ ih => exact fun m g => ih m (l.stay g loaded)

theorem Passes.empty {at_ : Look → μ → Prop} {P : Look → Prop} (s : σ) (h : ∀ t m, at_ t m → ¬P t) : Passes x at_ P s [] s :=
  .quiet fun t m p a => absurd p (h t m a)

theorem Passes.nothing {at_ : Look → μ → Prop} {P : Look → Prop} {s u : σ} (h : Passes x at_ P s [] u) :
    u = s ∧ ∀ t m, P t → at_ t m → x.wants s m = false := by
  cases h with
  | quiet h => exact ⟨rfl,h⟩

/-- One look. -/
private theorem one {at_ : Look → μ → Prop} (single : ∀ t m n, at_ t m → at_ t n → m = n) {s u : σ} {m : μ} (t : Look) (look : at_ t m) :
    (x.wants s m = false → Passes x at_ (· = t) s [] s) ∧ (x.wants s m = true → x.load s m = .ok u → Passes x at_ (· = t) s [m] u) := by
  refine ⟨fun h => .quiet fun t' m' e a => by subst e; rwa [single _ _ _ a look],fun h loaded => .load t rfl look h loaded (fun t' _ e lt => ?_) (.quiet fun t' _ e => ?_)⟩
  · subst e; simp only [Look.Lt] at lt; omega
  · obtain ⟨rfl,lt⟩ := e; simp only [Look.Lt] at lt; omega

variable {groups : List (List (List μ))}

private theorem sweep_passes (l : Leaves x Gone) {i j n k : Nat} {g : List (List μ)} {all : List μ} (hg : groups[i]? = some g) (hp : g[j]? = some all)
    (rows : List μ) : ∀ {r : Nat} {s u : σ} {rest left out : List μ}, all.drop r = rows → Cut Gone s rows rest → x.sweep s rest left = .ok (u,out) →
      ∃ ms rest', out = left.reverse ++ rest' ∧ Passes x (spot groups) (fun t => t.unit = i ∧ t.round = n ∧ t.shelf = j ∧ t.sweep = k ∧ r ≤ t.row) s ms u ∧
        Cut Gone u rows rest' ∧ rest'.length + ms.length = rest.length := by
  induction rows with
  | nil =>
    intro r s u rest left out e c ok
    cases c
    simp only [Search.sweep,Except.ok.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    refine ⟨[],[],by simp,.empty _ fun t m a p => ?_,.nil,rfl⟩
    obtain ⟨g',q,h1,h2,h3⟩ := a
    rw [p.1,hg] at h1; cases h1
    rw [p.2.2.1,hp] at h2; cases h2
    have := List.drop_eq_nil_iff.mp e
    rw [List.getElem?_eq_none (by omega)] at h3; cases h3
  | cons m rows ih =>
    intro r s u rest left out e c ok
    have here : all[r]? = some m := by
      have : (all.drop r)[0]? = some m := by rw [e]; rfl
      simpa using this
    have next : all.drop (r+1) = rows := by rw [← List.drop_drop,e]; rfl
    have look : spot groups ⟨i,n,j,k,r⟩ m := ⟨g,all,hg,hp,here⟩
    have join {v : σ} {ms ns : List μ} (a : Passes x (spot groups) (· = ⟨i,n,j,k,r⟩) s ms v)
        (b : Passes x (spot groups) (fun t => t.unit = i ∧ t.round = n ∧ t.shelf = j ∧ t.sweep = k ∧ r+1 ≤ t.row) v ns u) :
        Passes x (spot groups) (fun t => t.unit = i ∧ t.round = n ∧ t.shelf = j ∧ t.sweep = k ∧ r ≤ t.row) s (ms++ns) u := by
      refine (a.append b fun a b h k => ?_).of fun t _ _ => ?_
      · subst h; simp only [Look.Lt]; omega
      · cases t; simp only [Look.mk.injEq]; omega
    cases c with
    | gone gone c =>
      obtain ⟨ms,rest',e1,p,c,len⟩ := ih next c ok
      exact ⟨ms,rest',e1,join ((one (u := s) spot_one _ look).1 (l.no gone)) p,.gone (p.stay l _ gone) c,len⟩
    | @keep _ _ rest c =>
      unfold Search.sweep at ok
      split at ok
      · rename_i wanted
        split at ok
        · rename_i v loaded
          obtain ⟨ms,rest',e1,p,c,len⟩ := ih next (c.up fun _ g => l.stay g loaded) ok
          exact ⟨m::ms,rest',e1,join ((one spot_one _ look).2 wanted loaded) p,.gone (p.stay l _ (l.load loaded)) c,by simp only [List.length_cons]; omega⟩
        · cases ok
      · rename_i no
        obtain ⟨ms,rest',e1,p,c,len⟩ := ih next c ok
        exact ⟨ms,m::rest',by simp [e1],join ((one (u := s) spot_one _ look).1 (by simpa using no)) p,.keep c,by simp only [List.length_cons]; omega⟩

private theorem exhaust_passes (l : Leaves x Gone) {i j n : Nat} {g : List (List μ)} {all : List μ} (hg : groups[i]? = some g) (hp : g[j]? = some all)
    {k : Nat} {s u : σ} {pool rest : List μ} (c : Cut Gone s all pool) (ok : x.exhaust s pool = .ok (u,rest)) :
    ∃ ms, Passes x (spot groups) (fun t => t.unit = i ∧ t.round = n ∧ t.shelf = j ∧ k ≤ t.sweep) s ms u ∧ Cut Gone u all rest ∧
      rest.length + ms.length = pool.length := by
  unfold Search.exhaust at ok
  split at ok
  · cases ok
  rename_i v left swept
  obtain ⟨ms,rest',rfl,p,c',len⟩ := sweep_passes l (n := n) (k := k) hg hp all (r := 0) rfl c swept
  split at ok
  · rename_i less
    obtain ⟨ns,p',c'',len'⟩ := exhaust_passes l hg hp (n := n) (k := k+1) c' ok
    refine ⟨ms++ns,(p.append p' fun a b h k => ?_).of fun t _ _ => ?_,c'',by rw [List.length_append]; omega⟩
    · simp only [Look.Lt]; omega
    · omega
  · rename_i same
    simp only [Except.ok.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    cases List.length_eq_zero_iff.mp (show ms.length = 0 by omega)
    obtain ⟨rfl,quiet⟩ := p.nothing
    refine ⟨[],.quiet fun t m q a => quiet {t with sweep := k} m (by dsimp only at q ⊢; omega) a,c',len⟩
termination_by pool.length

/-- The shelves of a group, each without its files that are gone. -/
private inductive Cuts (Gone : σ → μ → Prop) (s : σ) : List (List μ) → List (List μ) → Prop
  | nil : Cuts Gone s [] []
  | cons {rows rest g pools} (one : Cut Gone s rows rest) (more : Cuts Gone s g pools) : Cuts Gone s (rows::g) (rest::pools)

private theorem Cuts.all (s : σ) : ∀ g : List (List μ), Cuts Gone s g g
  | [] => .nil
  | p::g => .cons (.all s p) (.all s g)

private theorem Cuts.up {s u : σ} (h : ∀ m, Gone s m → Gone u m) {g pools : List (List μ)} (c : Cuts Gone s g pools) : Cuts Gone u g pools := by
  induction c with
  | nil => exact .nil
  | cons a _ ih => exact .cons (a.up h) ih

private theorem round_passes (l : Leaves x Gone) {i n : Nat} {g : List (List μ)} (hg : groups[i]? = some g) (todo : List (List μ)) :
    ∀ {j : Nat} {s u : σ} {pools rest : List (List μ)}, g.drop j = todo → Cuts Gone s todo pools → x.round s pools = .ok (u,rest) →
      ∃ ms, Passes x (spot groups) (fun t => t.unit = i ∧ t.round = n ∧ j ≤ t.shelf) s ms u ∧ Cuts Gone u todo rest ∧
        Search.count rest + ms.length = Search.count pools := by
  induction todo with
  | nil =>
    intro j s u pools rest e c ok
    cases c
    simp only [Search.round,Except.ok.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    refine ⟨[],.empty _ fun t m a p => ?_,.nil,rfl⟩
    obtain ⟨g',q,h1,h2,_⟩ := a
    rw [p.1,hg] at h1; cases h1
    have := List.drop_eq_nil_iff.mp e
    rw [List.getElem?_eq_none (by omega)] at h2; cases h2
  | cons all todo ih =>
    intro j s u pools rest e c ok
    have here : g[j]? = some all := by
      have : (g.drop j)[0]? = some all := by rw [e]; rfl
      simpa using this
    have next : g.drop (j+1) = todo := by rw [← List.drop_drop,e]; rfl
    cases c with
    | cons c cs =>
      unfold Search.round at ok
      split at ok
      · cases ok
      rename_i v left one_
      split at ok
      · cases ok
      rename_i w lefts others
      simp only [Except.ok.injEq,Prod.mk.injEq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      obtain ⟨ms,p,c,len⟩ := exhaust_passes l (n := n) (k := 0) hg here c one_
      obtain ⟨ns,p',cs,len'⟩ := ih next (Cuts.up (p.stay l) cs) others
      refine ⟨ms++ns,(p.append p' fun a b h k => ?_).of fun t _ _ => ?_,.cons (c.up (p'.stay l)) cs,?_⟩
      · simp only [Look.Lt]; omega
      · omega
      · simp only [Search.count,List.map_cons,List.sum_cons,List.length_append] at *; omega

private theorem settle_passes (l : Leaves x Gone) {i : Nat} {g : List (List μ)} (hg : groups[i]? = some g) {n : Nat} {s u : σ} {pools rest : List (List μ)}
    (c : Cuts Gone s g pools) (ok : x.settle s pools = .ok (u,rest)) :
    ∃ ms, Passes x (spot groups) (fun t => t.unit = i ∧ n ≤ t.round) s ms u := by
  unfold Search.settle at ok
  split at ok
  · cases ok
  rename_i v left one_
  obtain ⟨ms,p,c',len⟩ := round_passes l (n := n) hg g (j := 0) rfl c one_
  split at ok
  · obtain ⟨ns,p'⟩ := settle_passes l hg (n := n+1) c' ok
    refine ⟨ms++ns,(p.append p' fun a b h k => ?_).of fun t _ _ => ?_⟩
    · simp only [Look.Lt]; omega
    · omega
  · simp only [Except.ok.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    cases List.length_eq_zero_iff.mp (show ms.length = 0 by omega)
    obtain ⟨rfl,quiet⟩ := p.nothing
    exact ⟨[],.quiet fun t m q a => quiet {t with round := n} m (by dsimp only at q ⊢; omega) a⟩
termination_by Search.count pools

private theorem run_from (l : Leaves x Gone) (todo : List (List (List μ))) : ∀ {i : Nat} {s u : σ}, groups.drop i = todo → x.run s todo = .ok u →
    ∃ ms, Passes x (spot groups) (fun t => i ≤ t.unit) s ms u := by
  induction todo with
  | nil =>
    intro i s u e ok
    cases ok
    refine ⟨[],.empty _ fun t m a p => ?_⟩
    obtain ⟨_,_,h,_⟩ := a
    have := List.drop_eq_nil_iff.mp e
    rw [List.getElem?_eq_none (by omega)] at h; cases h
  | cons g todo ih =>
    intro i s u e ok
    have here : groups[i]? = some g := by
      have : (groups.drop i)[0]? = some g := by rw [e]; rfl
      simpa using this
    have next : groups.drop (i+1) = todo := by rw [← List.drop_drop,e]; rfl
    simp only [Search.run,List.foldlM_cons] at ok
    obtain ⟨v,one_,ok⟩ := bind_ok.mp ok
    obtain ⟨⟨w,rest⟩,settled,ok'⟩ := bind_ok.mp one_
    cases ok'
    obtain ⟨ms,p⟩ := settle_passes l (n := 0) here (.all s g) settled
    obtain ⟨ns,p'⟩ := ih next ok
    refine ⟨ms++ns,(p.append p' fun a b h k => ?_).of fun t _ _ => ?_⟩
    · simp only [Look.Lt]; omega
    · omega

/-- **The search loads what the row of looks says.** -/
theorem run_passes (l : Leaves x Gone) {s u : σ} (ok : x.run s groups = .ok u) : ∃ ms, Passes x (spot groups) (fun _ => True) s ms u := by
  obtain ⟨ms,p⟩ := run_from l groups (i := 0) rfl ok
  exact ⟨ms,p.of fun _ _ _ => by simp⟩

end PeScan
