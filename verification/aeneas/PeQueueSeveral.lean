import PeQueueNews
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Tauto

/-! Taking the first several jobs of the queue together is taking them one after another. -/
namespace PeQueue

/-- Some steps of the queue. -/
inductive Steps (w : World) : State → State → Prop
  | refl (s : State) : Steps w s s
  | step {s t : State} {j js} (front : s.queue = j::js) (rest : Steps w (({s with queue := js}).step w j) t) : Steps w s t

theorem Steps.trans {w : World} {s t u : State} (h : Steps w s t) (k : Steps w t u) : Steps w s u := by
  induction h with
  | refl => exact k
  | step front _ ih => exact .step front (ih k)

theorem Steps.drains {w : World} {s t : State} (h : Steps w s t) (empty : t.queue = []) : State.Drains w s t := by
  induction h with
  | refl => exact .done empty
  | step front _ ih => exact .next front (ih empty)

theorem Steps.ahead {w : World} {news} {s t : State} (h : Steps w s t) (a : Ahead w news s) : Ahead w news t := by
  induction h with
  | refl => exact a
  | step front _ ih => exact ih (a.step front)

theorem Steps.due {w : World} {s t : State} (h : Steps w s t) (a : Due s) : Due t := by
  induction h with
  | refl => exact a
  | @step s _ j js front _ ih => exact ih (Due.step (s := {s with queue := js}) (a.other rfl rfl rfl rfl) j)

theorem Steps.meant {w : World} (lists : Lists w) {s t : State} (h : Steps w s t) (a : Meant w s) : Meant w t := by
  induction h with
  | refl => exact a
  | @step s _ j js front _ ih => exact ih (Meant.step (s := {s with queue := js}) lists (a.other rfl fun _ _ x => front ▸ List.mem_cons_of_mem _ x) j)

/-! What waits before doesn't matter to a step. -/

/-- With `js` before what waits. -/
def State.behind (js : List Job) (s : State) : State := {s with queue := js ++ s.queue}

/-- With this in place of what was loaded. -/
def State.having (p : Member → Bool) (l : List Job) (s : State) : State := {s with pulled := p, loaded := l}

theorem fold_comm {α : Type} {f : State → α → State} (g : State → State) (one : ∀ s a, g (f s a) = f (g s) a) (l : List α) : ∀ s, g (l.foldl f s) = l.foldl f (g s) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons a l ih => intro s; rw [List.foldl_cons,ih,one,List.foldl_cons]

theorem take_comm (g : State → State) (a : ∀ s x, g (State.define s x) = (g s).define x) (b : ∀ s x, g (State.refer s x) = (g s).refer x)
    (c : ∀ s x, g (State.ask s x) = (g s).ask x) (d : ∀ s x, g (State.ban s x) = (g s).ban x) (e : ∀ s x, g (State.declare s x) = (g s).declare x)
    (s : State) (r : Reads) : g (s.take r) = (g s).take r := by
  unfold State.take
  rw [fold_comm g e,fold_comm g d,fold_comm g c,fold_comm g b,fold_comm g a]

theorem behind_take (js : List Job) (s : State) (r : Reads) : (s.take r).behind js = (s.behind js).take r := by
  refine take_comm (State.behind js) (fun _ _ => rfl) (fun s x => ?_) (fun s x => ?_) (fun _ _ => rfl) (fun s x => ?_) s r
  · unfold State.refer State.behind State.fetch
    dsimp only
    split
    · rfl
    · split
      · rfl
      · split <;> simp
  · unfold State.ask State.behind
    dsimp only
    split <;> simp
  · unfold State.declare State.behind
    dsimp only
    split <;> rfl

theorem having_take (p : Member → Bool) (l : List Job) (s : State) (r : Reads) : (s.take r).having p l = (s.having p l).take r := by
  refine take_comm (State.having p l) (fun _ _ => rfl) (fun s x => ?_) (fun s x => ?_) (fun _ _ => rfl) (fun s x => ?_) s r
  · unfold State.refer State.having State.fetch
    dsimp only
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  · unfold State.ask State.having
    dsimp only
    split <;> rfl
  · unfold State.declare State.having
    dsimp only
    split <;> rfl

theorem behind_step (w : World) (js : List Job) (s : State) (j : Job) : (s.step w j).behind js = (s.behind js).step w j := by
  cases j with
  | file i => exact behind_take js _ _
  | library l =>
    refine fold_comm (State.behind js) (fun s x => ?_) _ s
    unfold State.offer State.behind State.fetch
    dsimp only
    split
    · rfl
    · split <;> simp
  | member m id =>
    unfold State.step
    dsimp only
    rw [show (s.behind js).pulled = s.pulled from rfl]
    split
    · rfl
    · exact behind_take js _ _

/-- **Several steps at once.** -/
theorem steps_many (w : World) : ∀ (js : List Job) {s : State} {rest : List Job}, s.queue = js ++ rest → Steps w s (js.foldl (State.step w) {s with queue := rest})
  | [], s, rest, front => by
    have : ({s with queue := rest} : State) = s := by rw [← show s.queue = rest from front]
    rw [List.foldl_nil,this]
    exact .refl s
  | j::js, s, rest, front => by
    refine .step front ?_
    show Steps w (({s with queue := js ++ rest} : State).step w j) _
    have : ({s with queue := js ++ rest} : State).step w j = (({s with queue := rest} : State).step w j).behind js := (behind_step w js {s with queue := rest} j).symm
    rw [this]
    exact steps_many w js (s := (({s with queue := rest} : State).step w j).behind js) rfl

/-! ## Files -/

/-- Files read ahead, each by what is new of it. -/
theorem files_many {w : World} {news : Nat → Reads → Prop} : ∀ {is : List Nat} {rs : List Reads}, List.Forall₂ news is rs → ∀ {s : State} {rest : List Job},
    s.queue = is.map .file ++ rest → Due s → Ahead w news s →
    (is.map Job.file).foldl (State.step w) {s with queue := rest} = (rs.foldl State.take {s with queue := rest}).having s.pulled (s.loaded ++ is.map .file) := by
  intro is rs h
  induction h with
  | nil => intro s rest _ _ _; simp [State.having]
  | @cons i r is rs new _ ih =>
    intro s rest front due ahead
    have new := (ahead.front front new)
    -- The first file's turn.
    have one : ({s with queue := rest} : State).step w (.file i) = (({s with queue := rest} : State).take r).having s.pulled (s.loaded ++ [.file i]) := by
      rw [having_take]
      show State.take _ (w.file i) = _
      symm
      exact News.take (s := {s with queue := rest, loaded := s.loaded ++ [.file i]}) (due.other rfl rfl rfl rfl) new
    have stepped : ({s with queue := is.map .file ++ rest} : State).step w (.file i) = (({s with queue := rest} : State).step w (.file i)).behind (is.map .file) :=
      (behind_step w _ {s with queue := rest} _).symm
    have ahead : Ahead w news (({s with queue := is.map .file ++ rest} : State).step w (.file i)) := ahead.step front
    have due : Due (({s with queue := is.map .file ++ rest} : State).step w (.file i)) := Due.step (s := {s with queue := is.map .file ++ rest}) (due.other rfl rfl rfl rfl) _
    rw [stepped] at ahead due
    have := ih (s := (({s with queue := rest} : State).step w (.file i)).behind (is.map .file)) rfl due ahead
    rw [List.map_cons,List.foldl_cons,List.foldl_cons]
    refine Eq.trans this ?_
    show State.having _ _ (rs.foldl State.take (({s with queue := rest} : State).step w (.file i))) = _
    show State.having (State.pulled (({s with queue := rest} : State).step w (.file i))) (State.loaded (({s with queue := rest} : State).step w (.file i)) ++ is.map .file) _ = _
    rw [one,← fold_comm (State.having _ _) (having_take _ _)]
    simp [State.having]

/-! ## Members -/

/-- Those of the members that weren't taken before, each where it comes first. -/
def firsts (p : Member → Bool) : List (Member × Nat) → List (Member × Nat)
  | [] => []
  | x::xs => if p x.1 then firsts p xs else x :: firsts (mark p x.1) xs

theorem firsts_mem {xs : List (Member × Nat)} : ∀ {p : Member → Bool}, ∀ x ∈ firsts p xs, x ∈ xs := by
  induction xs with
  | nil => exact fun x h => h
  | cons y xs ih =>
    intro p x h
    unfold firsts at h
    split at h
    · exact List.mem_cons_of_mem _ (ih x h)
    · exact (List.mem_cons.mp h).elim (fun e => e ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (ih x h)

/-- With these members taken. -/
def marks (p : Member → Bool) (xs : List (Member × Nat)) : Member → Bool := xs.foldl (fun p x => mark p x.1) p

theorem marks_iff (xs : List (Member × Nat)) : ∀ (p : Member → Bool) (m : Member), marks p xs m = true ↔ p m = true ∨ m ∈ xs.map (·.1) := by
  induction xs with
  | nil => simp [marks]
  | cons x xs ih => intro p m; rw [show marks p (x::xs) = marks (mark p x.1) xs from rfl,ih]; simp only [mark_iff,List.map_cons,List.mem_cons]; tauto

theorem firsts_new (xs : List (Member × Nat)) : ∀ (p : Member → Bool), ((firsts p xs).map (·.1)).Nodup ∧ ∀ x ∈ firsts p xs, p x.1 = false := by
  induction xs with
  | nil => simp [firsts]
  | cons x xs ih =>
    intro p
    unfold firsts
    cases h : p x.1 with
    | true => exact ih p
    | false =>
      obtain ⟨a,b⟩ := ih (mark p x.1)
      have b' : ∀ y ∈ firsts (mark p x.1) xs, y.1 ≠ x.1 ∧ p y.1 = false := fun y mem => by
        have := b y mem
        simpa [mark] using this
      simp only [Bool.false_eq_true,ite_false,List.map_cons,List.nodup_cons,List.mem_cons]
      refine ⟨⟨fun mem => ?_,a⟩,?_⟩
      · obtain ⟨y,mem,e⟩ := List.mem_map.mp mem; exact (b' y mem).1 e
      · rintro y (rfl | mem)
        · exact h
        · exact (b' y mem).2

theorem firsts_append (xs ys : List (Member × Nat)) : ∀ p, firsts p (xs ++ ys) = firsts p xs ++ firsts (marks p (firsts p xs)) ys := by
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro p
    rw [List.cons_append]
    cases h : p x.1 with
    | true =>
      have on : ∀ zs, firsts p (x::zs) = firsts p zs := fun zs => by simp [firsts,h]
      rw [on,on]; exact ih p
    | false =>
      have on : ∀ zs, firsts p (x::zs) = x :: firsts (mark p x.1) zs := fun zs => by simp [firsts,h]
      rw [on,on,List.cons_append,ih]; rfl

/-- What a member that was fetched is in the queue. -/
def asJob (x : Member × Nat) : Job := .member x.1 x.2

/-- Members read ahead, each by what is new of it since `s0`. -/
theorem members_many {w : World} {s0 : State} : ∀ (xs : List (Member × Nat)) {rs : List Reads} {s : State},
    List.Forall₂ (fun x r => News (s0.defined · = true) (Known s0) (w.member x.1) r) (firsts s.pulled xs) rs → Due s →
    (∀ id, s0.defined id = true → s.defined id = true) → (∀ id, s0.needed id = true → s.needed id = true) →
    (xs.map asJob).foldl (State.step w) s = (rs.foldl State.take s).having (marks s.pulled (firsts s.pulled xs)) (s.loaded ++ (firsts s.pulled xs).map asJob)
  | [], rs, s, h, _, _, _ => by cases h; simp [State.having,marks,firsts]
  | x::xs, rs, s, h, due, da, na => by
    rw [List.map_cons,List.foldl_cons]
    unfold firsts at h ⊢
    cases old : s.pulled x.1 with
    | true =>
      rw [old] at h
      have : s.step w (asJob x) = s := by unfold asJob State.step; dsimp only; rw [old]; rfl
      rw [this]
      exact members_many xs h due da na
    | false =>
      rw [old] at h
      simp only [Bool.false_eq_true,ite_false] at h ⊢
      cases h with
      | @cons _ r _ rs new more =>
      have one : s.step w (asJob x) = (s.take r).having (mark s.pulled x.1) (s.loaded ++ [asJob x]) := by
        rw [having_take]
        unfold asJob State.step
        dsimp only
        rw [old]
        symm
        exact News.take (s := {s with pulled := mark s.pulled x.1, loaded := s.loaded ++ [.member x.1 x.2]}) (due.other rfl rfl rfl rfl)
          (new.mono (fun id y => da id y) fun id y => y.imp (da id) (na id))
      have g := grows_take s r
      have := members_many xs (s0 := s0) (rs := rs) (s := (s.take r).having (mark s.pulled x.1) (s.loaded ++ [asJob x])) more ((due.take r).other rfl rfl rfl rfl)
        (fun id y => g.defined id (da id y)) (fun id y => g.needed id (na id y))
      rw [one]
      refine this.trans ?_
      rw [← fold_comm (State.having _ _) (having_take _ _),List.foldl_cons]
      simp [State.having,marks]
#print axioms files_many
#print axioms members_many

end PeQueue
