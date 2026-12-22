import LinkWorkerChunks

/-! Modify the local slice, then join its untouched prefix and
suffix. The record collector uses its own clamped run boundary. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Worker
set_option maxHeartbeats 2800000

variable {G V R α : Type} {w : Nat} {x : Iteration}

def replace (w : Nat) (x : Iteration) (xs : List α) (v : α) :=
  let start := base w x.chunk
  xs.take start ++ ((block w x.chunk xs).set x.offset v ++ (xs.drop start).drop w)

theorem replaced (xs : List α) (v : α) (within : x.offset < w) (inside : x.id w < xs.length) :
    replace w x xs v = xs.set (x.id w) v := by
  let start := base w x.chunk
  have pos : x.id w = start + x.offset := rfl
  have count : (xs.take start).length = start := by rw [List.length_take];omega
  have localIndex : x.offset < ((xs.drop start).take w).length := by
    rw [List.length_take,List.length_drop]
    omega
  have right : (xs.take start).length ≤ x.id w := by omega
  change xs.take start ++ (((xs.drop start).take w).set x.offset v ++ (xs.drop start).drop w) = _
  rw [← List.set_append_left _ _ localIndex,List.take_append_drop]
  calc
    _ = (xs.take start ++ xs.drop start).set (x.id w) v := by
      rw [List.set_append_right _ _ right,count,pos,Nat.add_sub_cancel_left]
    _ = _ := by rw [List.take_append_drop]

structure Row (G V R : Type) where
  global : G
  value : V
  record : Option R

structure Columns (G V R : Type) where
  globals : List G
  values : List V
  records : List (Option R)

def Columns.get (s : Columns G V R) (i : Nat) :=
  (s.globals[i]?,s.values[i]?,s.records[i]?)

def Row.words (a : Row G V R) := (some a.global,some a.value,some a.record)

def commit (w : Nat) (s : Columns G V R) (x : Iteration) (a : Row G V R) : Columns G V R :=
  ⟨replace w x s.globals a.global, replace w x s.values a.value,
    s.records.set (boundary w s.records.length x.chunk + x.offset) a.record⟩

theorem committed (s : Columns G V R) (a : Row G V R) (within : x.offset < w)
    (globals : x.id w < s.globals.length) (values : x.id w < s.values.length)
    (records : x.id w < s.records.length) (fits : x.id w ≤ Std.Usize.max) :
    Effect Columns.get s (commit w s x a) (x.id w) a.words := by
  have start : boundary w s.records.length x.chunk + x.offset = x.id w := by
    unfold Iteration.id base at records fits ⊢
    unfold boundary
    omega
  simp only [commit,start,replaced _ _ within globals,replaced _ _ within values]
  constructor
  · simp only [Columns.get,Row.words,List.getElem?_set_self globals,List.getElem?_set_self values,
      List.getElem?_set_self records]
  · intro j ne
    simp only [Columns.get,List.getElem?_set_ne (Ne.symm ne)]

theorem same_columns {s t : Columns G V R} (eq : ∀ i, s.get i = t.get i) : s = t := by
  obtain ⟨g,v,r⟩ := s
  obtain ⟨g',v',r'⟩ := t
  simp only [Columns.get,Prod.mk.injEq] at eq
  rw [Columns.mk.injEq]
  exact ⟨List.ext_getElem? fun i => (eq i).1, List.ext_getElem? fun i => (eq i).2.1,
    List.ext_getElem? fun i => (eq i).2.2⟩

end LinkReference.Worker
