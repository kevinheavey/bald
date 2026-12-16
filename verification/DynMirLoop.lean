import DynMirFrame

namespace Relr.Dynamic.MirExec
open Rust

set_option maxRecDepth 6000

theorem predicate (ids : List Nat) (key i : Nat) :
    invoke prior ids key i = ids[i]?.map (· == key) := by
  cases h : ids[i]? with
  | none =>
    have le := List.getElem?_eq_none_iff.mp h
    simp [invoke,steps,tick,machine,prior,applyAll,stmt,set,blank,take,copy,getSize,jump,List.lookup_cons,List.lookup_nil,
      Nat.not_lt.mpr le]
  | some d =>
    have lt := (List.getElem?_eq_some.mp h).1
    simp [invoke,steps,tick,machine,prior,applyAll,stmt,set,blank,take,copy,getSize,jump,List.lookup_cons,List.lookup_nil,
      lt,h]

def seen (ids : List Nat) (key : Nat) (acc : List Nat) :=
  acc.any fun j => ids[j]? == some key

theorem prior_checked {ids acc : List Nat} (key : Nat)
    (h : ∀ j ∈ acc, j < ids.length) :
    any (invoke prior ids key) acc = some (seen ids key acc) := by
  induction acc with
  | nil => rfl
  | cons j acc ih =>
    obtain ⟨lt,tail⟩ := List.forall_mem_cons.mp h
    simp only [seen] at *
    rw [any,predicate,List.getElem?_eq_getElem lt]
    by_cases b : ids[j] = key <;> simp [b,ih tail,List.getElem?_eq_getElem lt]

abbrev vm := machine (invoke prior)
abbrev runFrom (k pc : Nat) (f : Frame) :=
  steps vm retain k (.pending pc f)

structure Ready (ids : List Nat) (used : Nat → Bool) (n i : Nat) (acc : List Nat)
    (f : Frame) : Prop where
  uses : f 2 = .used used
  idsEq : f 3 = .ids ids
  vec : f 4 = .ids acc
  cur : f 8 = .cursor i n

def initial (ids : List Nat) (used : Nat → Bool) (n : Nat) :=
  let f := set (start n used ids) 4 (.ids [])
  let f := set (set (set f 7 (.size n)) 7 .dead) 6 (.cursor 0 n)
  let f := set (set f 5 (.cursor 0 n)) 6 .dead
  set (set f 8 (.cursor 0 n)) 5 .dead

theorem begin_loop (ids : List Nat) (used : Nat → Bool) (n : Nat) :
    runFrom 3 0 (start n used ids) = .pending 3 (initial ids used n) ∧
    Ready ids used n 0 [] (initial ids used n) := by
  exact ⟨rfl,⟨rfl,rfl,rfl,rfl⟩⟩

theorem finish {ids used n acc f} (r : Ready ids used n n acc f) :
    ∃ g, runFrom 3 3 f = .stopped g ∧ g 0 = .ids acc := by
  simp [runFrom,steps,tick,vm,machine,retain,applyAll,stmt,set,take,copy,getSize,jump,List.lookup_cons,List.lookup_nil,
    r.cur,r.vec]

theorem enter {ids used n i acc f key} (r : Ready ids used n i acc f)
    (lt : i < n) (fits : i < 2^32) (hit : ids[i]? = some key) :
    ∃ g, runFrom 5 3 f = .pending 10 g ∧ Ready ids used n (i+1) acc g ∧
      g 13 = .size key ∧ g 16 = .size i ∧ g 17 = .flag (used i) := by
  have ok := (List.getElem?_eq_some.mp hit).1
  simp [runFrom,steps,tick,vm,machine,retain,applyAll,stmt,set,take,copy,getSize,jump,List.lookup_cons,List.lookup_nil,
    r.cur,r.vec,r.idsEq,r.uses,lt,fits,hit,ok,guard,Nat.mod_eq_of_lt fits]
  constructor <;> simp [set,r.uses,r.idsEq,r.vec]

theorem exhausted {ids used n i acc f} (r : Ready ids used n i acc f)
    (lt : i < n) (endIds : ids.length ≤ i) : runFrom 3 3 f = .fault := by
  simp [runFrom,steps,tick,vm,machine,retain,applyAll,stmt,set,take,copy,getSize,jump,List.lookup_cons,List.lookup_nil,
    r.cur,r.idsEq,lt,Nat.not_lt.mpr endIds]

theorem test_used {ids used n i acc f key} (r : Ready ids used n (i+1) acc f)
    (k : f 13 = .size key) (d : f 16 = .size i) (yes : f 17 = .flag true)
    (valid : ∀ j ∈ acc, j < ids.length) :
    ∃ g, runFrom 4 10 f = .pending 14 g ∧ Ready ids used n (i+1) acc g ∧
      g 16 = .size i ∧ g 19 = .flag (seen ids key acc) := by
  simp [runFrom,steps,tick,vm,machine,retain,applyAll,stmt,set,take,copy,getSize,jump,List.lookup_cons,List.lookup_nil,
    r.cur,r.vec,r.idsEq,r.uses,k,d,yes,prior_checked key valid]
  constructor <;> simp [set,r.uses,r.idsEq,r.vec,r.cur]

theorem push {ids used n i acc f} (r : Ready ids used n (i+1) acc f)
    (d : f 16 = .size i) (no : f 19 = .flag false) :
    ∃ g, runFrom 3 14 f = .pending 3 g ∧ Ready ids used n (i+1) (acc ++ [i]) g := by
  simp [runFrom,steps,tick,vm,machine,retain,applyAll,stmt,set,take,copy,getSize,jump,List.lookup_cons,List.lookup_nil,
    r.vec,d,no]
  constructor <;> simp [set,r.uses,r.idsEq,r.cur]


theorem skip_unused (f : Frame) (b : f 17 = .flag false) :
    runFrom 1 10 f = .pending 3 f := by
  simp [runFrom,steps,tick,vm,machine,retain,applyAll,jump,b]

theorem skip_seen (f : Frame) (b : f 19 = .flag true) :
    runFrom 1 14 f = .pending 3 f := by
  simp [runFrom,steps,tick,vm,machine,retain,applyAll,jump,b,List.lookup_cons,List.lookup_nil]

end Relr.Dynamic.MirExec
