import LinkDeltaCells

/-! Transactional replay. A successful result carries the actual queue
and a kernel-checked equation for its execution on the predecessor.
Failures preserve the file and cache and do not end the history. -/
namespace LinkDelta

structure State (C : Type) where
  file : Option ByteArray
  cache : C

variable {C E : Type}

def State.input (s : State C) := s.file.getD ByteArray.empty

structure Update (s : State C) where
  file : ByteArray
  patch : Patch
  cache : C
  wrote : patch.run s.input = some file

abbrev Answer (s : State C) := Except String (Update s)
abbrev Repair (C E : Type) := (s : State C) → E → Answer s

def finish (s : State C) (pending : Option Patch) (cache : C) (message : String)
    (check : ByteArray → Except String Unit) : Answer s := do
  let some p := pending | throw message
  match h : p.run s.input with
  | none => throw message
  | some file =>
    check file
    return ⟨file,p,cache,h⟩

def result {s : State C} (a : Answer s) : Except String ByteArray := a.map Update.file

def commit {s : State C} : Answer s → State C
  | .error _ => s
  | .ok u => ⟨some u.file,u.cache⟩

theorem finish_exact (s : State C) (pending : Option Patch) (cache : C) (message : String)
    (check : ByteArray → Except String Unit) (expected : Option ByteArray)
    (same : (pending.bind fun p => p.run s.input) = expected) :
    result (finish s pending cache message check) = (do
      let some b := expected | throw message
      check b
      return b) := by
  subst expected
  cases pending with
  | none => rfl
  | some p =>
    simp only [finish,Option.bind_some]
    split
    · rename_i h
      rw [h]
      rfl
    · rename_i b h
      simp only [h]
      cases check b <;> rfl

theorem finish_cache {s : State C} {pending : Option Patch} {cache : C} {msg check} {u}
    (ok : finish s pending cache msg check = .ok u) :
    u.cache = cache ∧ pending = some u.patch := by
  cases pending with
  | none => contradiction
  | some p =>
    simp only [finish] at ok
    split at ok
    · contradiction
    · rename_i b h
      cases valid : check b <;> simp [valid,Bind.bind,Except.bind,pure,Except.pure] at ok
      subst u
      exact ⟨rfl,rfl⟩

def Equivalent (repair : Repair C E) (fresh : E → Except String ByteArray) :=
  ∀ s e, result (repair s e) = fresh e

def run (repair : Repair C E) : State C → List E → List (Except String ByteArray) × State C
  | s, [] => ([],s)
  | s, e::es =>
    let a := repair s e
    let tail := run repair (commit a) es
    (result a :: tail.1,tail.2)

def visible (old : Option ByteArray) : Except String ByteArray → Option ByteArray
  | .error _ => old
  | .ok file => some file

variable {repair : Repair C E} {fresh : E → Except String ByteArray}

/-- Equality of the *ordered* stream of files and error messages,
and the last publication after every prefix, including a suffix of
arbitrarily many rejections. -/
theorem history (eq : Equivalent repair fresh) (s : State C) (es : List E) :
    (run repair s es).1 = es.map fresh ∧
    (run repair s es).2.file = (es.map fresh).foldl visible s.file := by
  induction es generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨stream,last⟩ := ih (commit (repair s e))
    simp only [run,stream,last,List.map_cons,List.foldl_cons,← eq s e]
    cases repair s e <;> exact ⟨trivial,rfl⟩

theorem success (eq : Equivalent repair fresh) (s : State C) {e : E} {file : ByteArray}
    (ok : fresh e = .ok file) :
    ∃ u, repair s e = .ok u ∧ u.file = file ∧ u.patch.run s.input = some file := by
  rw [← eq s e] at ok
  cases h : repair s e with
  | error => rw [h] at ok; contradiction
  | ok u =>
    rw [h] at ok
    change Except.ok (ε := String) u.file = .ok file at ok
    cases ok
    exact ⟨u,rfl,rfl,u.wrote⟩

theorem refusal (eq : Equivalent repair fresh) (s : State C) {e : E} {msg : String}
    (bad : fresh e = .error msg) :
    repair s e = .error msg ∧ commit (repair s e) = s := by
  rw [← eq s e] at bad
  cases h : repair s e <;> rw [h] at bad
  · exact ⟨by rw [Except.error.inj bad],rfl⟩
  · contradiction

theorem append (repair : Repair C E) (s : State C) (xs ys : List E) :
    run repair s (xs ++ ys) =
      let pre := run repair s xs
      let post := run repair pre.2 ys
      (pre.1 ++ post.1,post.2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,run,ih]

theorem failures (eq : Equivalent repair fresh) (s : State C) (xs ys : List E)
    (bad : ∀ e ∈ ys, ∃ msg, fresh e = .error msg) :
    (run repair s (xs ++ ys)).2 = (run repair s xs).2 := by
  rw [append]
  suffices ∀ t, (run repair t ys).2 = t from this _
  induction ys with
  | nil => exact fun _ => rfl
  | cons y ys ih =>
    intro t
    obtain ⟨msg,err⟩ := bad y (by simp)
    rw [← eq t y] at err
    rw [run,ih (fun e m => bad e (List.mem_cons_of_mem _ m))]
    cases h : repair t y <;> first | rfl | rw [h] at err; contradiction

end LinkDelta
