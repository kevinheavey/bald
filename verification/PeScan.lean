import CoreLinkSearch

/-! GNU ld's way through the libraries, as a row of looks at files. The scan of `CoreLink.Search` and a queue that knows
when it comes to each name's next file both load what `Passes` says, so they load the same files in the same order. -/
namespace PeScan
open CoreLink

/-- A look at a file: the group, the round over it, the library in it, the sweep over that and the file's row in it. -/
structure Look where
  unit : Nat
  round : Nat
  shelf : Nat
  sweep : Nat
  row : Nat
  deriving DecidableEq

def Look.Lt (a b : Look) : Prop :=
  a.unit < b.unit ∨ (a.unit = b.unit ∧ (a.round < b.round ∨ (a.round = b.round ∧ (a.shelf < b.shelf ∨ (a.shelf = b.shelf ∧
    (a.sweep < b.sweep ∨ (a.sweep = b.sweep ∧ a.row < b.row)))))))

theorem Look.eq {a b : Look} (h1 : ¬a.Lt b) (h2 : ¬b.Lt a) : a = b := by
  cases a; cases b
  simp only [Lt,mk.injEq] at *
  omega

variable {σ μ ν : Type}

/-- Of the looks `P` at the files `at_`, one after another, each loads a file exactly if it is wanted then. -/
inductive Passes (x : Search σ μ) (at_ : Look → μ → Prop) : (Look → Prop) → σ → List μ → σ → Prop
  | quiet {P s} (none_ : ∀ t m, P t → at_ t m → x.wants s m = false) : Passes x at_ P s [] s
  | load {P s u v m ms} (t : Look) (here : P t) (look : at_ t m) (wanted : x.wants s m = true) (loaded : x.load s m = .ok u)
      (first : ∀ t' m', P t' → t'.Lt t → at_ t' m' → x.wants s m' = false) (rest : Passes x at_ (fun t' => P t' ∧ t.Lt t') u ms v) :
      Passes x at_ P s (m::ms) v

variable {x : Search σ μ} {at_ : Look → μ → Prop}

/-- This leaves no choice. -/
theorem Passes.same (one : ∀ t m n, at_ t m → at_ t n → m = n) {P : Look → Prop} {s u v : σ} {ms ns : List μ}
    (h : Passes x at_ P s ms u) (k : Passes x at_ P s ns v) : ms = ns ∧ u = v := by
  induction h generalizing ns v with
  | quiet none_ =>
    cases k with
    | quiet => exact ⟨rfl,rfl⟩
    | load t here look wanted => rw [none_ t _ here look] at wanted; cases wanted
  | load t here look wanted loaded first _ ih =>
    cases k with
    | quiet none_ => rw [none_ t _ here look] at wanted; cases wanted
    | load t' here' look' wanted' loaded' first' rest' =>
      have e : t = t' := Look.eq (fun lt => by rw [first' t _ here lt look] at wanted; cases wanted)
        (fun lt => by rw [first t' _ here' lt look'] at wanted'; cases wanted')
      subst e
      cases one _ _ _ look look'
      rw [loaded] at loaded'
      cases loaded'
      obtain ⟨rfl,rfl⟩ := ih rest'
      exact ⟨rfl,rfl⟩

theorem Passes.of {P Q : Look → Prop} {s u : σ} {ms : List μ} (same : ∀ t m, at_ t m → (P t ↔ Q t)) (h : Passes x at_ P s ms u) :
    Passes x at_ Q s ms u := by
  induction h generalizing Q with
  | quiet none_ => exact .quiet fun t m q a => none_ t m ((same t m a).mpr q) a
  | load t here look wanted loaded first _ ih =>
    exact .load t ((same t _ look).mp here) look wanted loaded (fun t' m' q lt a => first t' m' ((same t' m' a).mpr q) lt a)
      (ih fun t' m' a => and_congr_left' (same t' m' a))

/-- First some looks, and then later ones. -/
theorem Passes.append {A B : Look → Prop} {s u v : σ} {ms ns : List μ} (h : Passes x at_ A s ms u) (k : Passes x at_ B u ns v)
    (later : ∀ a b, A a → B b → a.Lt b) : Passes x at_ (fun t => A t ∨ B t) s (ms ++ ns) v := by
  induction h with
  | quiet none_ =>
    cases k with
    | quiet none' => exact .quiet fun t m p a => p.elim (none_ t m · a) (none' t m · a)
    | load t here look wanted loaded first rest =>
      refine .load t (.inr here) look wanted loaded (fun t' m' p lt a => p.elim (none_ t' m' · a) (first t' m' · lt a)) ?_
      refine rest.of fun t' _ _ => ⟨fun h => ⟨.inr h.1,h.2⟩,fun h => ⟨h.1.elim (fun a => ?_) id,h.2⟩⟩
      have := later _ _ a here
      have := h.2
      simp only [Look.Lt] at *; omega
  | load t here look wanted loaded first _ ih =>
    refine .load t (.inl here) look wanted loaded (fun t' m' p lt a => p.elim (first t' m' · lt a) fun b => ?_) ?_
    · have := later _ _ here b
      simp only [Look.Lt] at *; omega
    · refine (ih k fun a b p q => later a b p.1 q).of fun t' _ _ => ⟨fun h => h.elim (fun h => ⟨.inl h.1,h.2⟩) fun h => ⟨.inr h,later _ _ here h⟩,
        fun h => h.1.elim (fun a => .inl ⟨a,h.2⟩) .inr⟩

/-! ## A queue of names -/

/-- What a file of the scan does to names. `Open s n` says that `n` is asked for and has no definition yet, and `Offers s n m` that
file `m`, which isn't loaded, is wanted for it. -/
structure Names (x : Search σ μ) (Open : σ → ν → Prop) (Offers : σ → ν → μ → Prop) : Prop where
  wants : ∀ s m, x.wants s m = true ↔ ∃ n, Open s n ∧ Offers s n m
  /-- A file that isn't wanted for a name now is not wanted for it later. -/
  less : ∀ s u m m' n, x.load s m = .ok u → Offers u n m' → Offers s n m'
  once : ∀ s u m n, x.load s m = .ok u → ¬Offers u n m

/-- The queue holds names and looks. From `P` on, no file is wanted for an open name before the name's own look. -/
structure Waits (Open : σ → ν → Prop) (Offers : σ → ν → μ → Prop) (at_ : Look → μ → Prop) (P : Look → Prop) (s : σ) (q : List (Look × ν)) : Prop where
  ahead : ∀ n t m, P t → at_ t m → Open s n → Offers s n m → ∃ e ∈ q, e.2 = n ∧ ¬t.Lt e.1
  inside : ∀ e ∈ q, P e.1 ∨ (∀ m n, at_ e.1 m → ¬Offers s n m) ∧ ∀ t, e.1.Lt t → P t

/-- The queue's runs. An entry is dropped if its name isn't open any more, and moves on if its file isn't wanted for the name. -/
inductive Drains (x : Search σ μ) (Open : σ → ν → Prop) (Offers : σ → ν → μ → Prop) (at_ : Look → μ → Prop) :
    σ → List (Look × ν) → List μ → σ → Prop
  | done {s} : Drains x Open Offers at_ s [] [] s
  | order {s u q r ms} (same : q.Perm r) (rest : Drains x Open Offers at_ s r ms u) : Drains x Open Offers at_ s q ms u
  | drop {s u e q ms} (gone : ¬Open s e.2) (rest : Drains x Open Offers at_ s q ms u) : Drains x Open Offers at_ s (e::q) ms u
  /-- `more` is the name's next look, if there is one. -/
  | move {s u e q ms} (more : List (Look × ν)) (first : ∀ f ∈ q, ¬f.1.Lt e.1) (not_ : ∀ m, at_ e.1 m → ¬Offers s e.2 m)
      (next : ∀ t m, e.1.Lt t → at_ t m → Offers s e.2 m → ∃ f ∈ more, f.2 = e.2 ∧ ¬t.Lt f.1) (later : ∀ f ∈ more, e.1.Lt f.1)
      (rest : Drains x Open Offers at_ s (more ++ q) ms u) : Drains x Open Offers at_ s (e::q) ms u
  /-- `more` has the next looks of the names that are open now and were not before, and of this one if it still is. -/
  | load {s u v e q m ms} (more : List (Look × ν)) (first : ∀ f ∈ q, ¬f.1.Lt e.1) (look : at_ e.1 m) (open_ : Open s e.2) (offers : Offers s e.2 m)
      (loaded : x.load s m = .ok u)
      (next : ∀ n t m', e.1.Lt t → at_ t m' → Open u n → Offers u n m' → (Open s n → n = e.2) → ∃ f ∈ more, f.2 = n ∧ ¬t.Lt f.1)
      (later : ∀ f ∈ more, e.1.Lt f.1) (rest : Drains x Open Offers at_ u (more ++ q) ms v) : Drains x Open Offers at_ s (e::q) (m::ms) v

/-- **The queue loads what the scan loads.** -/
theorem Drains.passes {Open : σ → ν → Prop} {Offers : σ → ν → μ → Prop} (names : Names x Open Offers) (one : ∀ t m n, at_ t m → at_ t n → m = n)
    {s u : σ} {q : List (Look × ν)} {ms : List μ} (h : Drains x Open Offers at_ s q ms u) :
    ∀ {P : Look → Prop}, (∀ a b, P a → a.Lt b → P b) → Waits Open Offers at_ P s q → Passes x at_ P s ms u := by
  induction h with
  | done =>
    refine fun _ w => .quiet fun t m p a => Bool.eq_false_iff.mpr fun wanted => ?_
    obtain ⟨n,o,f⟩ := (names.wants _ _).mp wanted
    obtain ⟨_,none_,_⟩ := w.ahead n t m p a o f
    cases none_
  | order same _ ih =>
    exact fun up w => ih up ⟨fun n t m p a o f => let ⟨e,h,k⟩ := w.ahead n t m p a o f; ⟨e,same.mem_iff.mp h,k⟩,fun e h => w.inside e (same.mem_iff.mpr h)⟩
  | drop gone _ ih =>
    refine fun up w => ih up ⟨fun n t m p a o f => ?_,fun e h => w.inside e (by simp [h])⟩
    obtain ⟨e',h,k⟩ := w.ahead n t m p a o f
    rcases List.mem_cons.mp h with rfl | h
    · exact absurd (k.1 ▸ o) gone
    · exact ⟨e',h,k⟩
  | @move s u e q ms more first not_ next later _ ih =>
    refine fun up w => ih up ⟨fun n t m p a o f => ?_,fun f h => ?_⟩
    · obtain ⟨e',h,k⟩ := w.ahead n t m p a o f
      rcases List.mem_cons.mp h with rfl | h
      · obtain ⟨rfl,k⟩ := k
        by_cases lt : e'.1.Lt t
        · obtain ⟨g,mg,k⟩ := next t m lt a f
          exact ⟨g,by simp [mg],k⟩
        · exact absurd f (not_ m (Look.eq k lt ▸ a))
      · exact ⟨e',by simp [h],k⟩
    · rcases List.mem_append.mp h with h | h
      · exact .inl ((w.inside e (by simp)).elim (fun p => up _ _ p (later f h)) fun p => p.2 _ (later f h))
      · exact w.inside f (by simp [h])
  | @load s u v e q m ms more first look open_ offers loaded next later _ ih =>
    intro P up w
    have here : P e.1 := (w.inside e (by simp)).resolve_right fun h => h.1 _ _ look offers
    refine .load e.1 here look ((names.wants _ _).mpr ⟨_,open_,offers⟩) loaded (fun t m' p lt a => ?_)
      (ih (fun a b p lt => ⟨up a b p.1 lt,by have := p.2; simp only [Look.Lt] at *; omega⟩) ⟨fun n t m' p a o f => ?_,fun f h => ?_⟩)
    · refine Bool.eq_false_iff.mpr fun wanted => ?_
      obtain ⟨n,o,f⟩ := (names.wants _ _).mp wanted
      obtain ⟨e',h,_,k⟩ := w.ahead n t m' p a o f
      rcases List.mem_cons.mp h with rfl | h
      · exact k lt
      · have := first e' h
        simp only [Look.Lt] at *; omega
    · by_cases old : Open s n
      · obtain ⟨e',h,k⟩ := w.ahead n t m' p.1 a old (names.less _ _ _ _ _ loaded f)
        rcases List.mem_cons.mp h with rfl | h
        · obtain ⟨g,mg,k⟩ := next n t m' p.2 a o f fun _ => k.1.symm
          exact ⟨g,by simp [mg],k⟩
        · exact ⟨e',by simp [h],k⟩
      · obtain ⟨g,mg,k⟩ := next n t m' p.2 a o f fun h => absurd h old
        exact ⟨g,by simp [mg],k⟩
    · rcases List.mem_append.mp h with h | h
      · exact .inl ⟨up _ _ here (later f h),later f h⟩
      · by_cases lt : e.1.Lt f.1
        · exact .inl ⟨up _ _ here lt,lt⟩
        · rw [← Look.eq lt (first f h)]
          exact .inr ⟨fun m' n a => one _ _ _ look a ▸ names.once _ _ _ _ loaded,fun t lt => ⟨up _ _ here lt,lt⟩⟩

end PeScan
