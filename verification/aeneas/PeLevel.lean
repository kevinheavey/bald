import PeQueue

/-! Many files taken together, each worker with its own part of the names (`bald_pe_extract_level`), do what they do one after
another. -/
namespace PeLevel
open PeQueue (Member mark mark_iff)

/-- What happens to a name. -/
inductive Act where
  /-- Something loads for it. -/
  | load
  | define
  | refer
  /-- What was loaded for it is read. -/
  | claim
  /-- Nothing. -/
  | done
  deriving DecidableEq

/-- Something that happens to a name, at a place: a job and a place in it. -/
structure Event where
  place : Nat × Nat
  id : Nat
  act : Act

/-- What is known of the names. -/
@[ext] structure Names where
  defined : Nat → Bool
  needed : Nat → Bool
  settled : Nat → Bool

/-- A name to fetch, with its member. -/
abbrev Fetch := (Nat × Nat) × Nat × Member

variable (P : Nat → Option Member)

def Names.step (g : Names) (e : Event) : Names :=
  match e.act with
  | .define => {g with defined := mark g.defined e.id}
  | .refer => if g.defined e.id then g else
      {g with needed := mark g.needed e.id, settled := if (P e.id).isSome then mark g.settled e.id else g.settled}
  | _ => g

def Names.fetch (g : Names) (e : Event) : List Fetch :=
  match e.act with
  | .refer => if g.defined e.id || g.settled e.id then [] else ((P e.id).map fun m => (e.place,e.id,m)).toList
  | _ => []

def Names.after (g : Names) (es : List Event) : Names := es.foldl (Names.step P) g

def Names.fetches (g : Names) : List Event → List Fetch
  | [] => []
  | e::es => g.fetch P e ++ (g.step P e).fetches es

/-- The same is known of the names that `k` holds for. -/
def Names.Same (k : Nat → Bool) (g h : Names) : Prop :=
  ∀ id, k id = true → g.defined id = h.defined id ∧ g.needed id = h.needed id ∧ g.settled id = h.settled id

theorem mark_other {f : Nat → Bool} {a b : Nat} (h : b ≠ a) : mark f a b = f b := by simp [mark,h]

theorem same_step {k : Nat → Bool} {g h : Names} (same : g.Same k h) (e : Event) :
    (g.step P e).Same k (if k e.id then h.step P e else h) := by
  intro id here
  obtain ⟨a,b,c⟩ := same id here
  by_cases is : id = e.id
  · subst is
    rw [ite_eq_left here]
    unfold Names.step
    cases e.act <;> simp only [a,b,c,and_self]
    · simp [mark]
    · cases h.defined e.id <;> simp only [Bool.false_eq_true,ite_true,ite_false,a,b,c,and_self]
      cases (P e.id).isSome <;> simp [mark,c]
  · have : ∀ x : Names, (x.step P e).defined id = x.defined id ∧ (x.step P e).needed id = x.needed id ∧ (x.step P e).settled id = x.settled id := by
      intro x
      unfold Names.step
      cases e.act <;> simp only [and_self]
      · simp [mark_other is]
      · cases x.defined e.id <;> simp only [Bool.false_eq_true,ite_true,ite_false,and_self]
        cases (P e.id).isSome <;> simp [mark_other is]
    obtain ⟨a',b',c'⟩ := this g
    split
    · obtain ⟨a'',b'',c''⟩ := this h
      exact ⟨by rw [a',a'',a],by rw [b',b'',b],by rw [c',c'',c]⟩
    · exact ⟨a'.trans a,b'.trans b,c'.trans c⟩

/-- What happens to some names depends only on what happens to those. -/
theorem part_same (k : Nat → Bool) (es : List Event) : ∀ {g h : Names}, g.Same k h →
    (g.after P es).Same k (h.after P (es.filter fun e => k e.id)) ∧
      (h.fetches P (es.filter fun e => k e.id)) = (g.fetches P es).filter fun f => k f.2.1 := by
  induction es with
  | nil => exact fun same => ⟨same,rfl⟩
  | cons e es ih =>
    intro g h same
    have next := same_step P same e
    have mine : ∀ f ∈ g.fetch P e, f.2.1 = e.id := by
      unfold Names.fetch
      cases e.act <;> simp only [List.not_mem_nil,false_implies,implies_true]
      split
      · simp
      · cases P e.id <;> simp
    by_cases here : k e.id = true
    · rw [ite_eq_left here] at next
      obtain ⟨one,two⟩ := ih next
      rw [List.filter_cons_of_pos (p := fun e : Event => k e.id) here]
      refine ⟨one,?_⟩
      simp only [Names.fetches,List.filter_append,two]
      congr 1
      have : h.fetch P e = g.fetch P e := by
        obtain ⟨a,_,c⟩ := same e.id here
        unfold Names.fetch
        rw [a,c]
      rw [this]
      exact (List.filter_eq_self.mpr fun f m => by rw [mine f m]; exact here).symm
    · rw [ite_eq_right here] at next
      obtain ⟨one,two⟩ := ih next
      rw [List.filter_cons_of_neg (p := fun e : Event => k e.id) here]
      refine ⟨one,?_⟩
      simp only [Names.fetches,List.filter_append,two]
      have : (g.fetch P e).filter (fun f => k f.2.1) = [] := List.filter_eq_nil_iff.mpr fun f m => by rw [mine f m]; exact here
      rw [this,List.nil_append]

/-- What happens to a name that is defined already doesn't matter, and some events never do. -/
theorem known_same (known : Nat → Bool) (keep : Event → Bool) (rest : ∀ e, keep e = false → known e.id = true ∨ e.act ≠ .define ∧ e.act ≠ .refer) (es : List Event) :
    ∀ {g : Names}, (∀ id, known id = true → g.defined id = true) → g.after P (es.filter keep) = g.after P es ∧ g.fetches P (es.filter keep) = g.fetches P es := by
  induction es with
  | nil => exact fun _ => ⟨rfl,rfl⟩
  | cons e es ih =>
    intro g has
    have next : ∀ id, known id = true → (g.step P e).defined id = true := by
      intro id here
      unfold Names.step
      cases e.act <;> simp only [has id here]
      · simp [mark,has id here]
      · split <;> exact has id here
    obtain ⟨one,two⟩ := ih next
    cases here : keep e with
    | false =>
      rw [List.filter_cons_of_neg (by simp [here])]
      have stays : g.step P e = g ∧ g.fetch P e = [] := by
        unfold Names.step Names.fetch
        rcases rest e here with d | ⟨d1,d2⟩
        · have d := has _ d
          cases act : e.act <;> simp only [d,ite_true,Bool.true_or,and_self]
          refine ⟨?_,by trivial⟩
          ext id <;> simp only
          by_cases is : id = e.id
          · subst is; simp [mark,d]
          · rw [mark_other is]
        · cases act : e.act <;> simp_all
      obtain ⟨stays,none_⟩ := stays
      rw [stays] at one two
      simp only [Names.after,Names.fetches,List.foldl_cons,stays,none_,List.nil_append]
      exact ⟨one,two⟩
    | true =>
      rw [List.filter_cons_of_pos (by simp [here])]
      simp only [Names.after,Names.fetches,List.foldl_cons]
      exact ⟨one,by rw [two]⟩

theorem after_append (g : Names) (xs ys : List Event) : g.after P (xs ++ ys) = (g.after P xs).after P ys := List.foldl_append ..

theorem fetches_append (g : Names) (xs ys : List Event) : g.fetches P (xs ++ ys) = g.fetches P xs ++ (g.after P xs).fetches P ys := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,Names.fetches,ih,List.append_assoc]; rfl

/-- The places of fetches are those of the events. -/
theorem fetches_places (g : Names) (es : List Event) : ((g.fetches P es).map (·.1)).Sublist (es.map (·.place)) := by
  induction es generalizing g with
  | nil => exact .slnil
  | cons e es ih =>
    simp only [Names.fetches,List.map_append,List.map_cons]
    have : (g.fetch P e).map (·.1) = [] ∨ (g.fetch P e).map (·.1) = [e.place] := by
      unfold Names.fetch
      cases e.act <;> simp only [List.map_nil,true_or]
      split
      · exact .inl rfl
      · cases P e.id <;> simp
    rcases this with h | h <;> rw [h]
    · exact (ih _).cons _
    · exact (ih _).cons_cons _

theorem fetches_ids (es : List Event) : ∀ (g : Names), ∀ f ∈ g.fetches P es, ∃ e ∈ es, f.2.1 = e.id := by
  induction es with
  | nil => intro g f m; cases m
  | cons e es ih =>
    intro g f m
    rcases List.mem_append.mp m with m | m
    · refine ⟨e,List.mem_cons_self,?_⟩
      unfold Names.fetch at m
      cases h : e.act <;> simp only [h,List.not_mem_nil] at m
      split at m
      · cases m
      · cases p : P e.id <;> simp [p] at m
        rw [m]
    · obtain ⟨x,xm,is⟩ := ih _ f m
      exact ⟨x,List.mem_cons_of_mem _ xm,is⟩

/-- All parts of a list together, one after another. -/
theorem parts_perm {α : Type} (part : α → Nat) (n : Nat) : ∀ (xs : List α), (∀ x ∈ xs, part x < n) →
    ((List.range n).flatMap fun k => xs.filter fun x => decide (part x = k)).Perm xs := by
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons x xs ih =>
    intro small
    have ih := ih fun y m => small y (List.mem_cons_of_mem _ m)
    have here : part x < n := small x List.mem_cons_self
    refine List.Perm.trans ?_ (ih.cons x)
    have cut : List.range n = List.range (part x) ++ part x :: ((List.range (n - part x - 1)).map (part x + 1 + ·)) := by
      have : n = part x + (1 + (n - part x - 1)) := by omega
      conv => lhs; rw [this,List.range_add,List.range_add]
      simp [Function.comp_def,Nat.add_assoc]
    have other : ∀ ks : List Nat, part x ∉ ks → (ks.flatMap fun k => (x::xs).filter fun x => decide (part x = k)) =
        ks.flatMap fun k => xs.filter fun x => decide (part x = k) := by
      intro ks no
      simp only [List.flatMap_def]
      congr 1
      refine List.map_congr_left fun k m => ?_
      rw [List.filter_cons_of_neg (by simp; rintro rfl; exact no m)]
    rw [cut]
    simp only [List.flatMap_append,List.flatMap_cons]
    rw [other _ (by simp),other _ (by simp; omega),List.filter_cons_of_pos (by simp)]
    exact List.perm_middle.trans (List.Perm.refl _)

/-! ## In the model -/

/-- What the state knows of the names. -/
def known (s : PeQueue.State) : Names := ⟨s.defined,s.needed,s.settled⟩

/-- The state with this known of the names, and with these names fetched. -/
def with_ (s : PeQueue.State) (g : Names) (fs : List Fetch) : PeQueue.State :=
  {s with defined := g.defined, needed := g.needed, settled := g.settled, queue := s.queue ++ fs.map fun f => .member f.2.2 f.2.1}

def act (s : PeQueue.State) (e : Event) : PeQueue.State :=
  match e.act with
  | .define => s.define e.id
  | .refer => s.refer e.id
  | _ => s

theorem act_is (s : PeQueue.State) (e : Event) : act s e = with_ s ((known s).step s.provider e) ((known s).fetch s.provider e) := by
  unfold act Names.step Names.fetch with_ known
  cases e.act <;> simp only [List.map_nil,List.append_nil]
  · rfl
  unfold PeQueue.State.refer PeQueue.State.fetch
  by_cases d : s.defined e.id = true
  · simp [d]
  simp only [d,Bool.false_eq_true,ite_false,Bool.false_or]
  by_cases t : s.settled e.id = true
  · have : mark s.settled e.id = s.settled := by
      funext id
      by_cases is : id = e.id
      · subst is; simp [mark,t]
      · simp [mark_other is]
    simp [t,this]
  · cases p : s.provider e.id <;> simp [t]

theorem acts_are (es : List Event) : ∀ s : PeQueue.State,
    es.foldl act s = with_ s ((known s).after s.provider es) ((known s).fetches s.provider es) := by
  induction es with
  | nil => intro s; simp [with_,known,Names.after,Names.fetches]
  | cons e es ih =>
    intro s
    rw [List.foldl_cons,ih,act_is]
    simp [with_,known,Names.after,Names.fetches]

end PeLevel
