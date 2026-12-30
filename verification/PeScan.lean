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

/-- `t` is behind the last look that loaded a file. -/
def After (last : Option Look) (t : Look) : Prop := ∀ l, last = some l → l.Lt t

/-- One step of the scan: from `last` on, the first look at a file that is wanted. -/
structure Step (x : Search σ μ) (at_ : Look → μ → Prop) (s : σ) (last : Option Look) (t : Look) (m : μ) (u : σ) : Prop where
  after : After last t
  look : at_ t m
  wanted : x.wants s m = true
  loaded : x.load s m = .ok u
  first : ∀ t' m', After last t' → t'.Lt t → at_ t' m' → x.wants s m' = false

/-- The scan from `s0` has loaded `ms`, the last one at the look `last`. -/
inductive Scans (x : Search σ μ) (at_ : Look → μ → Prop) (s0 : σ) : List μ → σ → Option Look → Prop
  | start : Scans x at_ s0 [] s0 none
  | step {ms s last t m u} (sofar : Scans x at_ s0 ms s last) (next : Step x at_ s last t m u) : Scans x at_ s0 (ms ++ [m]) u (some t)

theorem Scans.then_ {s0 s v : σ} {ms : List μ} {last : Option Look} (h : Scans x at_ s0 ms s last) :
    ∀ {ns}, Passes x at_ (After last) s ns v → Passes x at_ (fun _ => True) s0 (ms ++ ns) v := by
  induction h with
  | start => exact fun p => p.of fun t _ _ => ⟨fun _ => trivial,fun _ _ => nofun⟩
  | step _ next ih =>
    intro ns p
    rw [List.append_assoc]
    refine ih (.load _ next.after next.look next.wanted next.loaded next.first (p.of fun t _ _ => ⟨fun h => ?_,fun h l e => by cases e; exact h.2⟩))
    have := h _ rfl
    exact ⟨fun l e => by have := next.after l e; simp only [Look.Lt] at *; omega,this⟩

/-- **When nothing is wanted any more, the scan is done.** -/
theorem Scans.passes {s0 s : σ} {ms : List μ} {last : Option Look} (h : Scans x at_ s0 ms s last)
    (quiet : ∀ t m, After last t → at_ t m → x.wants s m = false) : Passes x at_ (fun _ => True) s0 ms s := by
  simpa using h.then_ (.quiet quiet)

/-- The queue holds names and looks. After the last look, no file is wanted for an open name before the name's own look. -/
structure Waits (Open : σ → ν → Prop) (Offers : σ → ν → μ → Prop) (at_ : Look → μ → Prop) (last : Option Look) (s : σ) (q : List (Look × ν)) : Prop where
  ahead : ∀ n t m, After last t → at_ t m → Open s n → Offers s n m → ∃ e ∈ q, e.2 = n ∧ ¬t.Lt e.1
  inside : ∀ e ∈ q, After last e.1 ∨ (∀ m n, at_ e.1 m → ¬Offers s n m) ∧ ∀ t, e.1.Lt t → After last t

variable {Open : σ → ν → Prop} {Offers : σ → ν → μ → Prop} {last : Option Look} {s u : σ}

theorem After.up {a b : Look} (h : After last a) (lt : a.Lt b) : After last b := fun l e => by
  have := h l e; simp only [Look.Lt] at *; omega

theorem Waits.same {q r : List (Look × ν)} (w : Waits Open Offers at_ last s q) (same : ∀ e, e ∈ q ↔ e ∈ r) : Waits Open Offers at_ last s r :=
  ⟨fun n t m p a o f => let ⟨e,h,k⟩ := w.ahead n t m p a o f; ⟨e,(same e).mp h,k⟩,fun e h => w.inside e ((same e).mpr h)⟩

/-- An entry can go when its name isn't open any more. -/
theorem Waits.drop {e : Look × ν} {q : List (Look × ν)} (w : Waits Open Offers at_ last s (e::q)) (gone : ¬Open s e.2) : Waits Open Offers at_ last s q := by
  refine ⟨fun n t m p a o f => ?_,fun e h => w.inside e (by simp [h])⟩
  obtain ⟨e',h,k⟩ := w.ahead n t m p a o f
  rcases List.mem_cons.mp h with rfl | h
  · exact absurd (k.1 ▸ o) gone
  · exact ⟨e',h,k⟩

/-- An entry moves on to the name's next look, if its file isn't wanted for the name. -/
theorem Waits.move {e : Look × ν} {q : List (Look × ν)} (w : Waits Open Offers at_ last s (e::q)) (more : List (Look × ν))
    (not_ : ∀ m, at_ e.1 m → ¬Offers s e.2 m)
    (next : ∀ t m, e.1.Lt t → at_ t m → Offers s e.2 m → ∃ f ∈ more, f.2 = e.2 ∧ ¬t.Lt f.1) (later : ∀ f ∈ more, e.1.Lt f.1) : Waits Open Offers at_ last s (more ++ q) := by
  refine ⟨fun n t m p a o f => ?_,fun f h => ?_⟩
  · obtain ⟨e',h,k⟩ := w.ahead n t m p a o f
    rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨rfl,k⟩ := k
      by_cases lt : e'.1.Lt t
      · obtain ⟨g,mg,k⟩ := next t m lt a f
        exact ⟨g,by simp [mg],k⟩
      · exact absurd f (not_ m (Look.eq k lt ▸ a))
    · exact ⟨e',by simp [h],k⟩
  · rcases List.mem_append.mp h with h | h
    · exact .inl ((w.inside e (by simp)).elim (fun p => p.up (later f h)) fun p => p.2 _ (later f h))
    · exact w.inside f (by simp [h])

/-- **The first entry of the queue leads to the file that the scan loads next.** -/
theorem Waits.step {e : Look × ν} {q : List (Look × ν)} {m : μ} (w : Waits Open Offers at_ last s (e::q)) (names : Names x Open Offers)
    (first : ∀ f ∈ q, ¬f.1.Lt e.1) (look : at_ e.1 m) (open_ : Open s e.2) (offers : Offers s e.2 m) (loaded : x.load s m = .ok u) : Step x at_ s last e.1 m u := by
  have here : After last e.1 := (w.inside e (by simp)).resolve_right fun h => h.1 _ _ look offers
  refine ⟨here,look,(names.wants _ _).mpr ⟨_,open_,offers⟩,loaded,fun t m' p lt a => ?_⟩
  refine Bool.eq_false_iff.mpr fun wanted => ?_
  obtain ⟨n,o,f⟩ := (names.wants _ _).mp wanted
  obtain ⟨e',h,_,k⟩ := w.ahead n t m' p a o f
  rcases List.mem_cons.mp h with rfl | h
  · exact k lt
  · have := first e' h
    simp only [Look.Lt] at *; omega

/-- `more` has the next looks of the names that are open now and were not before, and of the first one if it still is. -/
theorem Waits.load {e : Look × ν} {q : List (Look × ν)} {m : μ} (w : Waits Open Offers at_ last s (e::q)) (names : Names x Open Offers)
    (one : ∀ t m n, at_ t m → at_ t n → m = n) (more : List (Look × ν)) (first : ∀ f ∈ q, ¬f.1.Lt e.1) (step : Step x at_ s last e.1 m u)
    (next : ∀ n t m', e.1.Lt t → at_ t m' → Open u n → Offers u n m' → (Open s n → n = e.2) → ∃ f ∈ more, f.2 = n ∧ ¬t.Lt f.1)
    (later : ∀ f ∈ more, e.1.Lt f.1) : Waits Open Offers at_ (some e.1) u (more ++ q) := by
  obtain ⟨here,look,_,loaded,_⟩ := step
  refine ⟨fun n t m' p a o f => ?_,fun f h => ?_⟩
  · have p := p _ rfl
    by_cases old : Open s n
    · obtain ⟨e',h,k⟩ := w.ahead n t m' (here.up p) a old (names.less _ _ _ _ _ loaded f)
      rcases List.mem_cons.mp h with rfl | h
      · obtain ⟨g,mg,k⟩ := next n t m' p a o f fun _ => k.1.symm
        exact ⟨g,by simp [mg],k⟩
      · exact ⟨e',by simp [h],k⟩
    · obtain ⟨g,mg,k⟩ := next n t m' p a o f fun h => absurd h old
      exact ⟨g,by simp [mg],k⟩
  · rcases List.mem_append.mp h with h | h
    · exact .inl fun l e => by cases e; exact later f h
    · by_cases lt : e.1.Lt f.1
      · exact .inl fun l e => by cases e; exact lt
      · rw [← Look.eq lt (first f h)]
        exact .inr ⟨fun m' n a => one _ _ _ look a ▸ names.once _ _ _ _ loaded,fun t lt l e => by cases e; exact lt⟩

/-- **An empty queue ends the scan.** -/
theorem Waits.quiet (w : Waits Open Offers at_ last s []) (names : Names x Open Offers) (t : Look) (m : μ) (p : After last t) (a : at_ t m) : x.wants s m = false := by
  refine Bool.eq_false_iff.mpr fun wanted => ?_
  obtain ⟨n,o,f⟩ := (names.wants _ _).mp wanted
  obtain ⟨_,none_,_⟩ := w.ahead n t m p a o f
  cases none_

end PeScan
