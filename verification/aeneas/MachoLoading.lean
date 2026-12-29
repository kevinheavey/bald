import CoreLinkWalk

/-! The order in which ld64.lld loads archive members, on plain numbers: names and members go by theirs. It is the Lean linker's walk
(`MachoLink.Choosing.walk`) without what files hold. -/
open CoreLink
namespace MachoLoading

structure World where
  /-- The first member that defines a name. -/
  definer : Nat → Option Nat
  defines : Nat → List Nat
  refers : Nat → List Nat

inductive Task where
  | start (member : Nat)
  | refer (name : Nat)
  | finish (member : Nat)
  /-- The archive's index says that a member defines the name. -/
  | register (name : Nat)

structure State where
  defined : Nat → Bool := fun _ => false
  /-- Something refers to the name. -/
  wanted : Nat → Bool := fun _ => false
  registered : Nat → Bool := fun _ => false
  /-- In the order of loading, which decides between weak definitions. -/
  loaded : List Nat := []
  /-- In the order of their contents in the image. -/
  placed : List Nat := []

def mark (f : Nat → Bool) (a : Nat) : Nat → Bool := fun b => decide (b = a) || f b

namespace World
variable (w : World)

def work (m : Nat) : List Task := .start m :: ((w.refers m).map .refer ++ [.finish m])

/-- The member that is loaded for a name, if it's still there. -/
def asks (s : State) (name : Nat) : List Nat := if s.defined name then [] else (w.definer name).toList

def step (s : State) : Task → State × List Nat
  | .start m => ({ s with defined := fun n => decide (n ∈ w.defines m) || s.defined n, loaded := s.loaded ++ [m] },[])
  | .refer n => ({ s with wanted := mark s.wanted n },if s.registered n then w.asks s n else [])
  | .finish m => ({ s with placed := s.placed ++ [m] },[])
  | .register n => ({ s with registered := mark s.registered n },if s.wanted n then w.asks s n else [])

/-- A member is loaded in the middle of the file that asks for it. -/
def walk : Walk State Task := ⟨fun s e => .ok (w.step s e),true⟩

def pool (members : Nat) : Pool Task := (Array.range members).map fun m => some (w.work m)

/-- The members `forced` are loaded first, while all names are registered. Then the names are registered one after another. -/
def loads (names members : Nat) (eager roots forced : List Nat) : Result State := do
  let start : State := { defined := fun n => decide (n ∈ eager), wanted := fun n => decide (n ∈ roots), registered := fun _ => true }
  let (pool,work) := (w.pool members).take forced
  let (s,pool) ← w.walk.run start pool work
  let (s,_) ← w.walk.run { s with registered := fun _ => false } pool ((List.range names).map .register)
  return s

/-- What to do with a file of the command line: read it, or register the names that it is the first to define. -/
def entry (eager : Nat → Bool) (f : Nat) : List Task :=
  if eager f then w.work f else ((w.defines f).filter fun i => decide (w.definer i = some f)).map .register

end World

theorem go_cons {σ ε : Type} {x : Walk σ ε} (deep : x.deep = true) {s t : σ} {pool : Pool ε} {e : ε} {asked : List Nat}
    (ok : x.step s e = .ok (t,asked)) (front : List ε) :
    x.go s pool (e::front) [] = x.go t (pool.take asked).1 ((pool.take asked).2 ++ front) [] := by
  rw [Walk.go]
  simp [ok,deep]

/-- Work that is done first can be done on its own. -/
theorem go_append {σ ε : Type} {x : Walk σ ε} (deep : x.deep = true) (s : σ) (pool : Pool ε) (front rest : List ε) :
    x.go s pool (front ++ rest) [] = (do let (t,left) ← x.go s pool front []; x.go t left rest []) := by
  match front with
  | [] => rw [Walk.go]; rfl
  | e::front =>
    cases ok : x.step s e with
    | error => rw [List.cons_append,Walk.go,Walk.go]; simp only [ok]; rfl
    | ok r =>
      obtain ⟨t,asked⟩ := r
      rw [List.cons_append,go_cons deep ok,go_cons deep ok,← List.append_assoc]
      exact go_append deep t _ _ rest
termination_by (pool.left,front.length)
decreasing_by
  rcases Pool.take_left (p := pool) (is := asked) with lt | eq
  · exact .left _ _ lt
  · simp only [eq,List.nil_append]; exact .right _ (by simp)

variable {w : World}

/-- A step of the walk. -/
theorem go_step (s : State) (left : Pool Task) (e : Task) (front : List Task) : w.walk.go s left (e::front) [] =
    w.walk.go (w.step s e).1 (left.take (w.step s e).2).1 ((left.take (w.step s e).2).2 ++ front) [] := go_cons rfl rfl front

/-- More definitions ask for less. -/
theorem asks_start {s : State} (m i a : Nat) (h : a ∈ w.asks (w.step s (.start m)).1 i) : a ∈ w.asks s i := by
  unfold World.asks at *
  by_cases d : s.defined i = true
  · simp [World.step,d] at h
  · rw [ite_eq_right (by simpa using d)]
    split at h
    · simp at h
    · exact h

/-- Members that are gone already are not loaded again. -/
theorem take_settled {ε : Type} {left : Pool ε} {ms : List Nat} (h : ∀ m ∈ ms, left.work? m = none) : left.take ms = (left,[]) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => rw [Pool.take]; simp only [h m (by simp)]; exact ih fun m' hm => h m' (by simp [hm])

end MachoLoading
