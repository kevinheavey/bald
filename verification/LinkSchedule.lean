/-!
Calls in the order in which a program makes them, where the program is a
table of words for each of its functions. A function can call another one,
run two at the same time or repeat one.

`Returns` is the set of all executions, with every interleaving of parallel
work. A `Contract` says which results a function needs and which it leaves.
If every word keeps the contract of its function, then no execution starts a
call before the calls that it needs (`ordered`).
-/
namespace LinkSchedule

variable {C F : Type}

/-- What a word observes. The result is none where the caller does not look
at it, for example since the call cannot fail. -/
inductive Event (C F : Type) where
  | call (c : C) (result : Option Bool)
  | enter (f : F) (result : Option Bool)
  /-- Both run, in any interleaving. -/
  | fork (f : F) (a : Option Bool) (g : F) (b : Option Bool)
  /-- Any number of rounds that succeed, then perhaps one that fails. -/
  | loop (f : F) (result : Option Bool)
  /-- A call that belongs to no stage has failed. -/
  | foreign
  deriving DecidableEq, Repr

/-- One path through a function and whether it returns without an error. -/
structure Word (C F : Type) where
  events : List (Event C F)
  ok : Bool
  deriving DecidableEq, Repr

/-- What an execution consists of. -/
inductive Atom (C : Type) where
  | call (c : C) (ok : Bool)
  | foreign
  deriving DecidableEq, Repr

inductive Interleave {A : Type} : List A → List A → List A → Prop where
  | nil : Interleave [] [] []
  | left {x xs ys zs} : Interleave xs ys zs → Interleave (x :: xs) ys (x :: zs)
  | right {y xs ys zs} : Interleave xs ys zs → Interleave xs (y :: ys) (y :: zs)

def Fits (seen : Option Bool) (result : Bool) : Prop := ∀ r, seen = some r → r = result

inductive Rounds (R : Bool → List (Atom C) → Prop) : Bool → List (Atom C) → Prop where
  | done : Rounds R true []
  | failed {as} : R false as → Rounds R false as
  | next {r as bs} : R true as → Rounds R r bs → Rounds R r (as ++ bs)

/-- The executions of the events of a word, given those of the functions that it calls. -/
inductive Runs (R : F → Bool → List (Atom C) → Prop) : List (Event C F) → List (Atom C) → Prop where
  | nil : Runs R [] []
  | call {c seen r es as} : Fits seen r → Runs R es as → Runs R (.call c seen :: es) (.call c r :: as)
  | enter {f seen r es as bs} : Fits seen r → R f r bs → Runs R es as →
      Runs R (.enter f seen :: es) (bs ++ as)
  | fork {f g a b r q es as bs cs ds} : Fits a r → Fits b q → R f r bs → R g q cs →
      Interleave bs cs ds → Runs R es as → Runs R (.fork f a g b :: es) (ds ++ as)
  | loop {f seen r es as bs} : Fits seen r → Rounds (R f) r bs → Runs R es as →
      Runs R (.loop f seen :: es) (bs ++ as)
  | foreign {es as} : Runs R es as → Runs R (.foreign :: es) (.foreign :: as)

/-- The executions of a function that returns after at most this many nested calls. -/
def Within (t : F → List (Word C F)) : Nat → F → Bool → List (Atom C) → Prop
  | 0 => fun _ _ _ => False
  | n+1 => fun f r as => ∃ w ∈ t f, w.ok = r ∧ Runs (Within t n) w.events as

/-- The executions of a function, with its result. -/
def Returns (t : F → List (Word C F)) (f : F) (r : Bool) (as : List (Atom C)) : Prop := ∃ n, Within t n f r as

/-! ## Which results exist

A set of calls is a number with one bit for each call. -/

/-- What a call needs, and what it makes invalid. -/
structure Rules (C : Type) where
  bit : C → Nat
  needs : C → Nat
  resets : C → Nat

def sub (a b : Nat) : Bool := a &&& b == a

theorem sub_bits {a b : Nat} : sub a b = true ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  unfold sub
  rw [beq_iff_eq]
  constructor
  · intro h i on
    have := congrArg (·.testBit i) h
    simp only [Nat.testBit_and,on,Bool.true_and] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases on : a.testBit i with
    | false => rfl
    | true => rw [h i on]; rfl

theorem sub_refl (a : Nat) : sub a a = true := sub_bits.mpr fun _ h => h
theorem sub_trans {a b c : Nat} (h : sub a b = true) (k : sub b c = true) : sub a c = true :=
  sub_bits.mpr fun i on => sub_bits.mp k i (sub_bits.mp h i on)

/-- Remove the bits of the second set. -/
def without (a b : Nat) : Nat := a ^^^ (a &&& b)

theorem without_bit (a b i : Nat) : (without a b).testBit i = (a.testBit i && !b.testBit i) := by
  unfold without
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

variable (u : Rules C) (t : F → List (Word C F))

/-- The results after a call that succeeds. -/
def Rules.add (have_ : Nat) (c : C) : Nat := without have_ (u.resets c) ||| 1 <<< u.bit c

theorem add_bit (a i : Nat) (c : C) : (u.add a c).testBit i =
    ((a.testBit i && !(u.resets c).testBit i) || decide (u.bit c = i)) := by
  unfold Rules.add
  rw [Nat.testBit_or,without_bit]
  congr 1
  rw [Nat.one_shiftLeft,Nat.testBit_two_pow]

theorem add_mono {a b : Nat} (c : C) (h : sub a b = true) : sub (u.add a c) (u.add b c) = true := by
  refine sub_bits.mpr fun i on => ?_
  rw [add_bit] at on ⊢
  simp only [Bool.or_eq_true,Bool.and_eq_true] at on ⊢
  exact on.imp (fun h' => ⟨sub_bits.mp h i h'.1,h'.2⟩) id

/-- Follow an execution. The result is none if a call starts too early. -/
def Rules.follow (have_ : Nat) : List (Atom C) → Option Nat
  | [] => some have_
  | .call c r :: as =>
    if sub (u.needs c) have_ then Rules.follow (if r then u.add have_ c else have_) as else none
  | .foreign :: as => Rules.follow have_ as

theorem follow_append (a : Nat) (xs ys : List (Atom C)) :
    u.follow a (xs ++ ys) = (u.follow a xs).bind fun b => u.follow b ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | call c r =>
      simp only [List.cons_append,Rules.follow]
      split
      · exact ih _
      · rfl
    | foreign => exact ih a

/-- More results never hurt. -/
theorem follow_mono {a b e : Nat} {xs : List (Atom C)} (h : sub a b = true) (run : u.follow a xs = some e) :
    ∃ k, u.follow b xs = some k ∧ sub e k = true := by
  induction xs generalizing a b with
  | nil =>
    cases run
    exact ⟨b,rfl,h⟩
  | cons x xs ih =>
    cases x with
    | call c r =>
      simp only [Rules.follow] at run ⊢
      split at run
      case isFalse => contradiction
      case isTrue ready =>
        rw [ite_eq_left (sub_trans ready h)]
        refine ih ?_ run
        cases r
        · exact h
        · exact add_mono u c h
    | foreign => exact ih h run

/-- No call of this execution resets a result. -/
def Rules.quiet (as : List (Atom C)) : Prop := ∀ c r, .call c r ∈ as → u.resets c = 0

theorem follow_grows {a e : Nat} {xs : List (Atom C)} (calm : u.quiet xs) (run : u.follow a xs = some e) :
    sub a e = true := by
  induction xs generalizing a with
  | nil =>
    cases run
    exact sub_refl _
  | cons x xs ih =>
    have rest : u.quiet xs := fun c r mem => calm c r (List.mem_cons_of_mem _ mem)
    cases x with
    | call c r =>
      simp only [Rules.follow] at run
      split at run
      case isFalse => contradiction
      case isTrue =>
        refine sub_trans ?_ (ih rest run)
        cases r
        · exact sub_refl a
        · refine sub_bits.mpr fun i on => ?_
          rw [ite_eq_left rfl,add_bit,on,calm c true List.mem_cons_self]
          simp
    | foreign => exact ih rest run

/-- Parallel work can start as soon as both parts could start alone. -/
theorem follow_interleave {a b c e k : Nat} {xs ys zs : List (Atom C)} (mix : Interleave xs ys zs)
    (calmx : u.quiet xs) (calmy : u.quiet ys) (left : u.follow a xs = some e) (right : u.follow b ys = some k)
    (la : sub a c = true) (lb : sub b c = true) :
    ∃ j, u.follow c zs = some j ∧ sub e j = true ∧ sub k j = true := by
  induction mix generalizing a b c with
  | nil =>
    cases left
    cases right
    exact ⟨c,rfl,la,lb⟩
  | @left x xs ys zs _ ih =>
    have rest : u.quiet xs := fun c r mem => calmx c r (List.mem_cons_of_mem _ mem)
    cases x with
    | call d r =>
      simp only [Rules.follow] at left ⊢
      split at left
      case isFalse => contradiction
      case isTrue ready =>
        rw [ite_eq_left (sub_trans ready la)]
        have none_ := calmx d r List.mem_cons_self
        refine ih rest calmy left right ?_ ?_
        · cases r
          · exact la
          · exact add_mono u d la
        · refine sub_trans lb ?_
          cases r
          · exact sub_refl c
          · refine sub_bits.mpr fun i on => ?_
            rw [ite_eq_left rfl,add_bit,on,none_]
            simp
    | foreign => exact ih rest calmy left right la lb
  | @right y xs ys zs _ ih =>
    have rest : u.quiet ys := fun c r mem => calmy c r (List.mem_cons_of_mem _ mem)
    cases y with
    | call d r =>
      simp only [Rules.follow] at right ⊢
      split at right
      case isFalse => contradiction
      case isTrue ready =>
        rw [ite_eq_left (sub_trans ready lb)]
        have none_ := calmy d r List.mem_cons_self
        refine ih calmx rest left right ?_ ?_
        · refine sub_trans la ?_
          cases r
          · exact sub_refl c
          · refine sub_bits.mpr fun i on => ?_
            rw [ite_eq_left rfl,add_bit,on,none_]
            simp
        · cases r
          · exact lb
          · exact add_mono u d lb
    | foreign => exact ih calmx rest left right la lb

/-! ## Contracts

What each function needs and leaves behind can be checked one word at a time,
from the contracts of the functions that the word calls. -/

structure Contract where
  /-- The results that exist before the function starts. -/
  needs : Nat
  /-- The results that exist when it returns without an error. -/
  gives : Nat
  /-- No call in it resets a result. -/
  calm : Bool
  deriving DecidableEq, Repr

def when (seen : Option Bool) (a : Nat) : Nat := if seen = some true then a else 0

/-- The results that exist after an event, or none if a call can start too early. -/
def event (k : F → Contract) (a : Nat) : Event C F → Option Nat
  | .call c seen =>
    if sub (u.needs c) a then
      some (if seen = some true then u.add a c else if seen = some false ∨ u.resets c = 0 then a else 0)
    else none
  | .enter f seen =>
    if sub (k f).needs a then some ((if (k f).calm then a else 0) ||| when seen (k f).gives) else none
  | .fork f x g y =>
    if sub (k f).needs a && sub (k g).needs a && (k f).calm && (k g).calm then
      some (a ||| (when x (k f).gives ||| when y (k g).gives))
    else none
  | .loop f seen =>
    if sub (k f).needs a && ((k f).calm || sub (k f).needs (k f).gives) then
      some (when seen (if (k f).calm then a else a &&& (k f).gives))
    else none
  | .foreign => some a

def walk (k : F → Contract) (a : Nat) (es : List (Event C F)) : Option Nat := es.foldlM (event u k) a

def still (k : F → Contract) : Event C F → Bool
  | .call c _ => u.resets c == 0
  | .enter f _ | .loop f _ => (k f).calm
  | .fork f _ g _ => (k f).calm && (k g).calm
  | .foreign => true

/-- The words of this function keep its contract if the functions that they call keep theirs. -/
def keeps (k : F → Contract) (f : F) : Bool := (t f).all fun w =>
  (match walk u k (k f).needs w.events with
    | none => false
    | some e => !w.ok || sub (k f).gives e) && (!(k f).calm || w.events.all (still u k))

theorem interleave_mem {A : Type} {xs ys zs : List A} (h : Interleave xs ys zs) : ∀ z, z ∈ zs ↔ z ∈ xs ∨ z ∈ ys := by
  induction h with
  | nil => simp
  | left _ ih => intro z; simp [ih,or_assoc]
  | right _ ih => intro z; simp only [List.mem_cons,ih]; exact or_left_comm

theorem runs_cons {R : F → Bool → List (Atom C) → Prop} {e : Event C F} {es : List (Event C F)} {zs : List (Atom C)}
    (run : Runs R (e :: es) zs) : ∃ as bs, zs = as ++ bs ∧ Runs R [e] as ∧ Runs R es bs := by
  cases run with
  | @call c seen r _ as fits rest => exact ⟨[.call c r],as,rfl,.call fits .nil,rest⟩
  | @enter _ _ _ _ as bs fits ran rest =>
    exact ⟨bs,as,rfl,by simpa using Runs.enter fits ran .nil,rest⟩
  | @fork _ _ _ _ _ _ _ as _ _ ds fx fy left right mix rest =>
    exact ⟨ds,as,rfl,by simpa using Runs.fork fx fy left right mix .nil,rest⟩
  | @loop _ _ _ _ as bs fits rounds rest => exact ⟨bs,as,rfl,by simpa using Runs.loop fits rounds .nil,rest⟩
  | @foreign _ as rest => exact ⟨[.foreign],as,rfl,.foreign .nil,rest⟩

theorem quiet_append {xs ys : List (Atom C)} (h : u.quiet xs) (k : u.quiet ys) : u.quiet (xs ++ ys) := fun c r mem =>
  (List.mem_append.mp mem).elim (h c r) (k c r)

theorem sub_or {a b c : Nat} (h : sub a c = true) (k : sub b c = true) : sub (a ||| b) c = true :=
  sub_bits.mpr fun i on => by
    rw [Nat.testBit_or,Bool.or_eq_true] at on
    exact on.elim (sub_bits.mp h i) (sub_bits.mp k i)

theorem sub_zero (a : Nat) : sub 0 a = true := sub_bits.mpr fun i on => by simp at on

theorem sub_and {a b : Nat} : sub (a &&& b) a = true ∧ sub (a &&& b) b = true :=
  ⟨sub_bits.mpr fun i on => by simp at on; exact on.1,sub_bits.mpr fun i on => by simp at on; exact on.2⟩

theorem sub_when {seen : Option Bool} {r : Bool} {a e : Nat} (fits : Fits seen r) (h : r = true → sub a e = true) :
    sub (when seen a) e = true := by
  unfold when
  split
  · rename_i eq
    exact h (fits true eq).symm
  · exact sub_zero e

/-- What a contract promises about the executions of a function. -/
def Kept (k : F → Contract) (R : F → Bool → List (Atom C) → Prop) : Prop := ∀ f r as, R f r as →
  ((k f).calm = true → u.quiet as) ∧
    ∀ a, sub (k f).needs a = true → ∃ e, u.follow a as = some e ∧ (r = true → sub (k f).gives e = true)

variable {u}

theorem quiet_one {k : F → Contract} {R : F → Bool → List (Atom C) → Prop} (ok : Kept u k R) {e : Event C F}
    (h : still u k e = true) {as : List (Atom C)} (run : Runs R [e] as) : u.quiet as := by
  cases run with
  | @call c seen r _ _ _ rest =>
    cases rest
    intro d q mem
    cases List.mem_singleton.mp mem
    simpa [still] using h
  | enter _ ran rest =>
    cases rest
    rw [List.append_nil]
    exact (ok _ _ _ ran).1 h
  | fork _ _ left right mix rest =>
    cases rest
    rw [List.append_nil]
    simp only [still,Bool.and_eq_true] at h
    intro c r mem
    exact ((interleave_mem mix _).mp mem).elim ((ok _ _ _ left).1 h.1 c r) ((ok _ _ _ right).1 h.2 c r)
  | loop _ rounds rest =>
    cases rest
    rw [List.append_nil]
    rename_i fits_
    clear fits_
    induction rounds with
    | done => intro c r mem; cases mem
    | failed ran => exact (ok _ _ _ ran).1 h
    | next ran _ more => exact quiet_append u ((ok _ _ _ ran).1 h) more
  | foreign rest => cases rest; intro c r mem; simp at mem

theorem quiet_all {k : F → Contract} {R : F → Bool → List (Atom C) → Prop} (ok : Kept u k R) {es : List (Event C F)}
    (h : es.all (still u k) = true) {as : List (Atom C)} (run : Runs R es as) : u.quiet as := by
  induction es generalizing as with
  | nil => cases run; intro c r mem; cases mem
  | cons e es ih =>
    obtain ⟨xs,ys,rfl,one,rest⟩ := runs_cons run
    simp only [List.all_cons,Bool.and_eq_true] at h
    exact quiet_append u (quiet_one ok h.1 one) (ih h.2 rest)

theorem rounds_kept {k : F → Contract} {R : F → Bool → List (Atom C) → Prop} (ok : Kept u k R) {f : F}
    (stable : (k f).calm = true ∨ sub (k f).needs (k f).gives = true) {r : Bool} {as : List (Atom C)}
    (run : Rounds (R f) r as) : ∀ a, sub (k f).needs a = true → ∃ e, u.follow a as = some e ∧
      (r = true → sub (if (k f).calm then a else a &&& (k f).gives) e = true) := by
  induction run with
  | done =>
    intro a _
    refine ⟨a,rfl,fun _ => ?_⟩
    split
    · exact sub_refl a
    · exact sub_and.1
  | failed ran =>
    intro a h
    obtain ⟨e,eq,_⟩ := (ok _ _ _ ran).2 a h
    exact ⟨e,eq,(nomatch ·)⟩
  | next ran _ ih =>
    intro a h
    obtain ⟨quiet,each⟩ := ok _ _ _ ran
    obtain ⟨e,eq,good⟩ := each a h
    have good := good rfl
    have grows (c : (k f).calm = true) : sub a e = true := follow_grows u (quiet c) eq
    have ready : sub (k f).needs e = true := stable.elim (fun c => sub_trans h (grows c)) fun s => sub_trans s good
    obtain ⟨j,more,last⟩ := ih e ready
    refine ⟨j,by rw [follow_append,eq]; exact more,fun ok => sub_trans ?_ (last ok)⟩
    split
    · rename_i c
      exact grows c
    · exact sub_bits.mpr fun i on => by
        have := sub_bits.mp sub_and.2 i on
        rw [Nat.testBit_and,sub_bits.mp good i this,this]
        rfl

theorem event_kept {k : F → Contract} {R : F → Bool → List (Atom C) → Prop} (ok : Kept u k R) {e : Event C F}
    {a b : Nat} (h : event u k a e = some b) {as : List (Atom C)} (run : Runs R [e] as) :
    ∃ j, u.follow a as = some j ∧ sub b j = true := by
  cases run with
  | @call c seen r _ _ fits rest =>
    cases rest
    simp only [event] at h
    split at h
    case isFalse => contradiction
    case isTrue ready =>
      cases h
      simp only [Rules.follow,ready,ite_true]
      refine ⟨_,rfl,?_⟩
      split
      · rename_i eq
        rw [← fits true eq]
        exact sub_refl _
      · split
        · rename_i no low
          cases r with
          | false => exact sub_refl a
          | true =>
            rcases low with eq | none_
            · cases fits false eq
            · refine sub_bits.mpr fun i on => ?_
              simp [add_bit,on,none_]
        · exact sub_zero _
  | enter fits ran rest =>
    cases rest
    rw [List.append_nil]
    simp only [event] at h
    split at h
    case isFalse => contradiction
    case isTrue ready =>
      cases h
      obtain ⟨quiet,each⟩ := ok _ _ _ ran
      obtain ⟨j,eq,good⟩ := each a ready
      refine ⟨j,eq,sub_or ?_ (sub_when fits good)⟩
      split
      · rename_i c
        exact follow_grows u (quiet c) eq
      · exact sub_zero j
  | fork fx fy left right mix rest =>
    cases rest
    rw [List.append_nil]
    simp only [event] at h
    split at h
    case isFalse => contradiction
    case isTrue ready =>
      cases h
      simp only [Bool.and_eq_true] at ready
      obtain ⟨⟨⟨nf,ng⟩,cf⟩,cg⟩ := ready
      obtain ⟨qf,ef⟩ := ok _ _ _ left
      obtain ⟨qg,eg⟩ := ok _ _ _ right
      obtain ⟨e,le,goodl⟩ := ef a nf
      obtain ⟨q,re,goodr⟩ := eg a ng
      obtain ⟨j,eq,ej,qj⟩ := follow_interleave u mix (qf cf) (qg cg) le re (sub_refl a) (sub_refl a)
      exact ⟨j,eq,sub_or (sub_trans (follow_grows u (qf cf) le) ej)
        (sub_or (sub_when fx fun h => sub_trans (goodl h) ej) (sub_when fy fun h => sub_trans (goodr h) qj))⟩
  | loop fits rounds rest =>
    cases rest
    rw [List.append_nil]
    simp only [event] at h
    split at h
    case isFalse => contradiction
    case isTrue ready =>
      cases h
      simp only [Bool.and_eq_true,Bool.or_eq_true] at ready
      obtain ⟨j,eq,good⟩ := rounds_kept ok ready.2 rounds a ready.1
      exact ⟨j,eq,sub_when fits good⟩
  | foreign rest =>
    cases rest
    cases h
    exact ⟨_,rfl,sub_refl _⟩

theorem walk_kept {k : F → Contract} {R : F → Bool → List (Atom C) → Prop} (ok : Kept u k R) {es : List (Event C F)}
    {a b : Nat} (h : walk u k a es = some b) {as : List (Atom C)} (run : Runs R es as) :
    ∃ j, u.follow a as = some j ∧ sub b j = true := by
  induction es generalizing a as with
  | nil =>
    cases run
    cases h
    exact ⟨_,rfl,sub_refl _⟩
  | cons e es ih =>
    obtain ⟨xs,ys,rfl,one,rest⟩ := runs_cons run
    simp only [walk,List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨m,here,h⟩ := h
    obtain ⟨j,eq,le⟩ := event_kept ok here one
    obtain ⟨i,more,last⟩ := ih h rest
    obtain ⟨q,final,up⟩ := follow_mono u le more
    exact ⟨q,by rw [follow_append,eq]; exact final,sub_trans last up⟩

variable {t}

/-- No execution starts a call before the calls that it needs have succeeded. -/
theorem ordered {k : F → Contract} (h : ∀ f, keeps u t k f = true) : Kept u k (Returns t) := by
  have each : ∀ n, Kept u k (Within t n) := by
    intro n
    induction n with
    | zero => intro f r as run; cases run
    | succ n ih =>
      rintro f r as ⟨w,mem,rfl,run⟩
      have here := List.all_eq_true.mp (h f) w mem
      simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at here
      obtain ⟨path,quiet⟩ := here
      constructor
      · intro c
        exact quiet_all ih (quiet.resolve_left (by simp [c])) run
      · intro a ready
        cases eq : walk u k (k f).needs w.events with
        | none => simp [eq] at path
        | some b =>
          obtain ⟨j,ran,le⟩ := walk_kept ih eq run
          obtain ⟨i,more,up⟩ := follow_mono u ready ran
          refine ⟨i,more,fun good => ?_⟩
          simp only [eq,Bool.or_eq_true,Bool.not_eq_true'] at path
          exact sub_trans (sub_trans (path.resolve_left (by simp [good])) le) up
  rintro f r as ⟨n,run⟩
  exact each n f r as run

variable (t)

/-! ## Errors -/

/-- This event has failed. -/
def Event.bad : Event C F → Bool
  | .call _ r | .enter _ r | .loop _ r => r == some false
  | .fork _ a _ b => a == some false || b == some false
  | .foreign => true

/-- The caller has seen that this event succeeded. -/
def Event.good : Event C F → Bool
  | .call _ r | .enter _ r | .loop _ r => r == some true
  | .fork _ a _ b => a == some true && b == some true
  | .foreign => false

/-- A path that succeeds has looked at every result, and one that fails has a reason. -/
def Word.honest (w : Word C F) : Bool := if w.ok then w.events.all Event.good else w.events.any Event.bad

def Atom.failed : Atom C → Prop
  | .call _ r => r = false
  | .foreign => True

theorem interleave_any {xs ys zs : List (Atom C)} (h : Interleave xs ys zs) (p : Atom C → Prop) :
    (∃ z ∈ zs, p z) ↔ (∃ z ∈ xs, p z) ∨ ∃ z ∈ ys, p z := by
  constructor
  · rintro ⟨z,mem,hz⟩
    exact ((interleave_mem h z).mp mem).imp (⟨z,·,hz⟩) (⟨z,·,hz⟩)
  · rintro (⟨z,mem,hz⟩ | ⟨z,mem,hz⟩)
    · exact ⟨z,(interleave_mem h z).mpr (.inl mem),hz⟩
    · exact ⟨z,(interleave_mem h z).mpr (.inr mem),hz⟩

/-- A function fails exactly if a call in it has failed. -/
theorem faults (h : ∀ f, ∀ w ∈ t f, w.honest = true) {f : F} {r : Bool} {as : List (Atom C)}
    (run : Returns t f r as) : r = false ↔ ∃ x ∈ as, x.failed := by
  obtain ⟨m,run⟩ := run
  induction m generalizing f r as with
  | zero => cases run
  | succ m ih =>
    obtain ⟨w,mem,rfl,run⟩ := run
    have rounds_ {f r as} (run : Rounds (Within t m f) r as) : r = false ↔ ∃ x ∈ as, x.failed := by
      induction run with
      | done => simp
      | failed ran => exact ih ran
      | next ran _ more =>
        have clean := ih ran
        simp only [List.mem_append,or_and_right,exists_or,← clean,more]
        simp
    have total : ∀ es as, Runs (Within t m) es as →
        (es.all Event.good = true → ¬∃ x ∈ as, x.failed) ∧ (es.any Event.bad = true → ∃ x ∈ as, x.failed) := by
      intro es
      induction es with
      | nil => intro as run; cases run; simp
      | cons e es rest =>
        intro zs run
        obtain ⟨xs,ys,rfl,one,more⟩ := runs_cons run
        have ⟨restGood,restBad⟩ := rest ys more
        have here : (e.good = true → ¬∃ x ∈ xs, x.failed) ∧ (e.bad = true → ∃ x ∈ xs, x.failed) := by
          clear restGood restBad rest run more
          cases one with
          | @call c seen r _ _ fits nil_ =>
            cases nil_
            simp only [Event.good,Event.bad,beq_iff_eq,List.mem_singleton,exists_eq_left,Atom.failed]
            exact ⟨fun h => by simp [← fits true h],fun h => (fits false h).symm⟩
          | @enter f seen r _ _ bs fits ran nil_ =>
            cases nil_
            simp only [Event.good,Event.bad,beq_iff_eq,List.append_nil]
            rw [← ih ran]
            exact ⟨fun h => by simp [← fits true h],fun h => (fits false h).symm⟩
          | @fork f g x y r q _ _ bs cs ds fx fy left right mix nil_ =>
            cases nil_
            simp only [Event.good,Event.bad,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.append_nil]
            rw [interleave_any mix,← ih left,← ih right]
            exact ⟨fun ⟨h,k⟩ => by simp [← fx true h,← fy true k],
              Or.imp (fun h => (fx false h).symm) (fun h => (fy false h).symm)⟩
          | @loop f seen r _ _ bs fits rounds nil_ =>
            cases nil_
            simp only [Event.good,Event.bad,beq_iff_eq,List.append_nil]
            rw [← rounds_ rounds]
            exact ⟨fun h => by simp [← fits true h],fun h => (fits false h).symm⟩
          | foreign nil_ => cases nil_; simp [Event.good,Atom.failed]
        simp only [List.all_cons,List.any_cons,Bool.and_eq_true,Bool.or_eq_true,List.mem_append,or_and_right,exists_or]
        exact ⟨fun ⟨a,b⟩ => not_or.mpr ⟨here.1 a,restGood b⟩,Or.imp here.2 restBad⟩
    have fact := h f w mem
    obtain ⟨good,bad⟩ := total _ _ run
    unfold Word.honest at fact
    cases eq : w.ok with
    | true =>
      rw [eq,ite_eq_left rfl] at fact
      exact ⟨(nomatch ·),fun some_ => (good fact some_).elim⟩
    | false =>
      rw [eq,ite_eq_right (by simp)] at fact
      exact ⟨fun _ => bad fact,fun _ => rfl⟩

#print axioms ordered
#print axioms faults
end LinkSchedule
