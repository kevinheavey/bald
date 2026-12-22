import LinkWorkerOrder
import GlobalRecordInputs

/-! Enumerate the paired runs and their local indices. The final
record boundary may saturate before it is clamped. Actual worker
bases and all callback indices stay in range without saturation. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Worker
set_option maxHeartbeats 3000000

structure Config where
  width : Nat
  bits : Nat

def parameters (requested : Std.Usize) : Option (Nat × Nat) → Result Config
  | none => fail .panic
  | some (minimum,bits) => ok ⟨max requested.val minimum,bits⟩

def configure (requested : Std.Usize) := parameters requested GlobalRecords.project

def config (requested : Std.Usize) : Config := ⟨max requested.val 1024,64⟩

theorem configured (requested : Std.Usize) :
    configure requested = ok (config requested) ∧
      0 < (config requested).width ∧ (config requested).width ≤ Std.Usize.max := by
  refine ⟨congrArg (parameters requested) GlobalRecords.projected,?_,?_⟩
  · simp [config]
  · simp only [config,max_le_iff]
    constructor <;> scalar_tac

def chunkCount (w len : Nat) := if len = 0 then 0 else (len - 1) / w + 1

def base (w k : Nat) := k * w

def boundary (w len k : Nat) := min (min (k*w) Std.Usize.max) len

def block {α : Type} (w k : Nat) (xs : List α) := (xs.drop (base w k)).take w

structure Iteration where
  chunk : Nat
  offset : Nat

def Iteration.id (w : Nat) (x : Iteration) := base w x.chunk + x.offset

def positions (w len k : Nat) :=
  (List.range (min w (len - base w k))).map (Iteration.mk k)

def tasks (w len : Nat) := (List.range (chunkCount w len)).flatMap (positions w len)

variable {w len k : Nat} {x : Iteration} {α : Type}

theorem below (positive : 0 < w) (valid : k < chunkCount w len) : base w k < len := by
  unfold chunkCount at valid
  split at valid
  · omega
  exact Nat.lt_of_le_of_lt ((Nat.le_div_iff_mul_le positive).mp (Nat.le_of_lt_succ valid)) (by omega)

theorem enough (positive : 0 < w) (len : Nat) : len ≤ chunkCount w len * w := by
  unfold chunkCount
  split
  · omega
  have : len - 1 < ((len-1)/w+1)*w := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)
  omega

theorem clamped (room : len ≤ Std.Usize.max) (w k : Nat) :
    boundary w len k = min (k*w) len := by unfold boundary; omega

theorem span (positive : 0 < w) (room : len ≤ Std.Usize.max)
    (valid : k < chunkCount w len) :
    boundary w len k = base w k ∧
      boundary w len (k+1) = base w k + min w (len - base w k) := by
  have bound := below positive valid
  unfold base at *
  rw [clamped room,clamped room,Nat.succ_mul]
  omega

private theorem prefix_ids (w len n : Nat) :
    (((List.range n).flatMap (positions w len)).map (Iteration.id w)) =
      List.range (min (n*w) len) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.map_append,ih,
      positions,List.map_map,Nat.succ_mul]
    have grow : min (n*w+w) len = min (n*w) len + min w (len - n*w) := by omega
    rw [grow,List.range_add]
    by_cases h : n*w ≤ len
    · rw [Nat.min_eq_left h]
      rfl
    · have empty : len - n*w = 0 := by omega
      simp [base,empty]

theorem coverage (positive : 0 < w) (len : Nat) :
    (tasks w len).map (Iteration.id w) = List.range len := by
  rw [tasks,prefix_ids,Nat.min_eq_right (enough positive len)]

theorem final_boundary (positive : 0 < w) (room : len ≤ Std.Usize.max) :
    boundary w len (chunkCount w len) = len := by
  rw [clamped room,Nat.min_eq_right (enough positive len)]

theorem task (mem : x ∈ tasks w len) : x.chunk < chunkCount w len ∧
    x.offset < w ∧ x.id w < len := by
  obtain ⟨k,hit,row⟩ := List.mem_flatMap.mp mem
  obtain ⟨i,inside,rfl⟩ := List.mem_map.mp row
  have := List.mem_range.mp inside
  exact ⟨List.mem_range.mp hit,by dsimp;omega,by simp only [Iteration.id];omega⟩

theorem lane {xs : List α} (mem : x ∈ tasks w xs.length) :
    x.offset < (block w x.chunk xs).length := by
  obtain ⟨_,localIndex,inside⟩ := task mem
  rw [block,List.length_take,List.length_drop]
  unfold Iteration.id at inside
  omega

theorem local_read (xs : List α) (inside : x.offset < w) :
    (block w x.chunk xs)[x.offset]? = xs[x.id w]? := by
  rw [block,List.getElem?_take,ite_eq_left inside,List.getElem?_drop]
  rfl

end LinkReference.Worker
