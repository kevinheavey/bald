import DynRestart
import DynThinExtract

/-! State reset after a speculative attempt has joined, and repeated
replay under an advancing group library visibility frontier. -/
namespace Relr.Dynamic.Restart

abbrev Cell (n : Nat) := Fin n × Bool
abbrev Table (n : Nat) := Cell n → Nat

def zero (t : Table n) (c : Cell n) : Table n := fun k => if k == c then 0 else t k

theorem cleared (t : Table n) (order : List (Cell n)) (k : Cell n) :
    order.foldl zero t k = if k ∈ order then 0 else t k := by
  induction order generalizing t with
  | nil => simp
  | cons c order ih =>
    rw [List.foldl_cons,ih]
    by_cases h : k ∈ order <;> simp [h,zero]

def resetOrder (n : Nat) := ((List.range n).pmap (fun i hi => (⟨i,hi⟩ : Fin n)) (fun _ h => List.mem_range.mp h)).flatMap fun i => [(i,false),(i,true)]

theorem clearedBoth (t : Table n) (order : List (Cell n))
    (sched : order.Perm (resetOrder n)) :
    order.foldl zero t = fun _ => 0 := by
  funext k
  rw [cleared,ite_eq_left]
  apply sched.mem_iff.mpr
  obtain ⟨i,s⟩ := k
  exact List.mem_flatMap.mpr ⟨i,List.mem_pmap.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩,by cases s <;> simp⟩

structure State (n : Nat) where
  table : Table n
  reports : List Nat
  live : List Nat
  picks : List Nat

def reset (s : State n) (schedule : List (Cell n)) (recorded : Nat) (eager : List Nat) : State n :=
  ⟨schedule.foldl zero s.table,s.reports.take recorded,eager,[]⟩

theorem restored (s : State n) (schedule : List (Cell n)) (before after eager : List Nat)
    (sched : schedule.Perm (resetOrder n)) (report : s.reports = before ++ after) :
    reset s schedule before.length eager = ⟨fun _ => 0,before,eager,[]⟩ := by
  simp [reset,clearedBoth s.table schedule sched,report]

def rerun (m : Mode) (conflict contest sorted : Bool)
    (s : State n) (schedule : List (Cell n)) (recorded : Nat) (eager : List Nat)
    (ordered : Mode → State n → State n) : State n :=
  match replay m conflict contest sorted with
  | none => s
  | some k => ordered k (reset s schedule recorded eager)

theorem recovery (m : Mode) (compact conflict contest sorted : Bool)
    (s : State n) (schedule : List (Cell n)) (before after eager : List Nat)
    (ordered : Mode → State n → State n)
    (sched : schedule.Perm (resetOrder n)) (report : s.reports = before ++ after)
    (abort : stop m compact conflict contest) :
    rerun m conflict contest sorted s schedule before.length eager ordered =
    ordered (if m == .watched then .depth else .scan) ⟨fun _ => 0,before,eager,[]⟩ := by
  simp only [rerun,(owner _ _ _ _ sorted abort).1,restored s schedule before after eager sched report]

/-- No state, selected member or reason appended in either discarded
attempt can affect the ordered retry. This also covers late conflicts
where early termination was disabled. -/
theorem isolated (m k : Mode) (conflict contest sorted : Bool)
    (s t : State n) (a b : List (Cell n)) (before xs ys eager : List Nat)
    (ordered : Mode → State n → State n)
    (sa : a.Perm (resetOrder n)) (sb : b.Perm (resetOrder n))
    (rs : s.reports = before ++ xs) (rt : t.reports = before ++ ys)
    (go : replay m conflict contest sorted = some k) :
    rerun m conflict contest sorted s a before.length eager ordered =
    rerun m conflict contest sorted t b before.length eager ordered := by
  simp only [rerun,go,restored s a before xs eager sa rs,restored t b before ys eager sb rt]

def gnu (upgrade : Bool) (roots : List Archive.Bytes) (files : List Archive.File)
    (_ : Mode) (s : State n) : State n :=
  let r := Archive.run ⟨false,upgrade⟩ files.length (Archive.initial roots) files
  {s with picks := r.chosen.map Archive.File.id, live := r.chosen.map Archive.File.id}

theorem scan (upgrade : Bool) (roots : List Archive.Bytes) (files : List Archive.File)
    (s : State n) (schedule : List (Cell n)) (before after eager : List Nat)
    (sched : schedule.Perm (resetOrder n)) (report : s.reports = before ++ after)
    (conflict contest sorted : Bool) (reason : contest ∨ ¬sorted) :
    let out := rerun .speculative conflict contest sorted s schedule before.length eager
      (gnu upgrade roots files)
    let p := Archive.Policy.mk false upgrade
    let r := Archive.run p files.length (Archive.initial roots) files
    Archive.Trace p (Archive.initial roots) files r.chosen r.rest r.state ∧
    out.picks = r.chosen.map Archive.File.id ∧ out.reports = before ∧
    (∀ x ∈ r.rest, ¬Archive.eligible p r.state x) := by
  have go : replay .speculative conflict contest sorted = some .scan := by
    rcases reason with yes|no <;> simp [replay,Source.lldReplay,Source.gnuReplay, *]
  have tr := Archive.sound ⟨false,upgrade⟩ files.length (Archive.initial roots) files (Nat.le_refl _)
  simp only [rerun,go,restored s schedule before after eager sched report]
  exact ⟨tr,rfl,rfl,(Archive.partition tr).2⟩

/-- Each successful group query changes exactly one previously absent
pass. A query that preserves the prior selection still consumes that
opportunity. -/
inductive Change : List (Option Nat) → List (Option Nat) → Prop where
  | accept (p : Nat) (t : List (Option Nat)) : Change (none::t) (some p::t)
  | skip (x : Option Nat) {a b} : Change a b → Change (x::a) (x::b)

def left (xs : List (Option Nat)) := (xs.filter Option.isNone).length

theorem advances {a b : List (Option Nat)} (change : Change a b) :
    left a = left b + 1 ∧ a.length = b.length ∧
    ∀ (i p : Nat), a[i]? = some (some p) → b[i]? = some (some p) := by
  induction change with
  | accept p t =>
    refine ⟨by simp [left],rfl,?_⟩
    intro i v h
    cases i
    · simp at h
    · simpa using h
  | skip x _ ih =>
    refine ⟨?_,by simp [ih.2.1],?_⟩
    · have h := ih.1
      unfold left at *
      cases x <;> simp [h]
    · intro i p eq
      cases i with
      | zero => simpa using eq
      | succ i => simpa using ih.2.2 i p (by simpa using eq)

inductive Updates : List (Option Nat) → Nat → List (Option Nat) → Prop where
  | done (a) : Updates a 0 a
  | more {a b c k} : Change a b → Updates b k c → Updates a (k+1) c

theorem limit {a b : List (Option Nat)} {k : Nat} (h : Updates a k b) :
    left b + k = left a ∧ k ≤ a.length := by
  have eq : left b + k = left a := by
    induction h with
    | done => rfl
    | more change _ ih => rw [← Nat.add_assoc,ih,(advances change).1]
  have le : left a ≤ a.length := List.length_filter_le _ _
  exact ⟨eq,by omega⟩

end Relr.Dynamic.Restart
