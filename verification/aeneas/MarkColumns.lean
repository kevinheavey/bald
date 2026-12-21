import MarkHot

/-! The mathematical row concatenates occupied columns in word order.
Each word contributes its population exactly once. -/
open Aeneas Aeneas.Std
namespace Wasm.Marks

abbrev Cell := Std.Usize × Std.Usize
abbrev Point := Nat × Nat
abbrev Rows := alloc.vec.Vec Cell
abbrev Words := alloc.vec.Vec Std.U64
abbrev Output := alloc.vec.Vec Cell

def point (x : Cell) : Point := (x.1.val,x.2.val)
def project (v : Output) := v.val.map point
def count (ws : List Std.U64) := (ws.map (fun w => (hot w.bv).length)).sum
def part (k : Nat) (w : Std.U64) := (hot w.bv).map (k*64 + ·)

def columns : Nat → List Std.U64 → List Nat
  | _, [] => []
  | k, w :: ws => part k w ++ columns (k+1) ws

theorem length (ws : List Std.U64) (k : Nat) :
    (columns k ws).length = count ws := by
  induction ws generalizing k with
  | nil => simp [columns,count]
  | cons w ws ih => simp [columns,part,ih,count]

theorem limits {k i : Nat} {w : Std.U64} (h : i ∈ part k w) :
    k*64 ≤ i ∧ i < (k+1)*64 := by
  obtain ⟨j,inWord,rfl⟩ := List.mem_map.mp h
  have := ((mem _ _).mp inWord).1
  omega

theorem inPart (i k : Nat) (w : Std.U64) :
    i ∈ part k w ↔ i / 64 = k ∧ w.bv.getLsbD (i%64) = true := by
  constructor
  · intro h
    have := limits h
    obtain ⟨j,inWord,rfl⟩ := List.mem_map.mp h
    obtain ⟨low,on⟩ := (mem _ _).mp inWord
    rw [show (k*64+j)%64 = j by omega]
    exact ⟨by omega,on⟩
  · rintro ⟨whereAt,on⟩
    exact List.mem_map.mpr ⟨i%64,(mem _ _).mpr ⟨by omega,on⟩,by omega⟩

theorem lower {ws : List Std.U64} {i k : Nat} (h : i ∈ columns k ws) :
    k*64 ≤ i := by
  induction ws generalizing k with
  | nil => simp [columns] at h
  | cons w ws ih =>
    rcases List.mem_append.mp h with head | tail
    · exact (limits head).1
    · have := ih tail
      omega

theorem ordered (ws : List Std.U64) (k : Nat) :
    (columns k ws).Pairwise (· < ·) := by
  induction ws generalizing k with
  | nil => simp [columns]
  | cons w ws ih =>
    rw [columns,List.pairwise_append]
    refine ⟨?_,ih _,fun _ h _ t => Nat.lt_of_lt_of_le (limits h).2 (lower t)⟩
    rw [part,List.pairwise_map]
    exact (increasing w.bv).imp (by intros; omega)

theorem select (ws : List Std.U64) (k i : Nat) :
    i ∈ columns k ws ↔ ∃ j w, ws[j]? = some w ∧
      i / 64 = k + j ∧ w.bv.getLsbD (i%64) = true := by
  induction ws generalizing k with
  | nil => simp [columns]
  | cons w ws ih =>
    rw [columns,List.mem_append,inPart,ih]
    constructor
    · rintro (⟨atK,on⟩ | ⟨j,x,get,atJ,on⟩)
      · exact ⟨0,w,rfl,atK,on⟩
      · exact ⟨j+1,x,get,by omega,on⟩
    · rintro ⟨j,x,get,atJ,on⟩
      cases j with
      | zero =>
        simp at get
        subst x
        exact .inl ⟨atJ,on⟩
      | succ j => exact .inr ⟨j,x,get,by omega,on⟩

#print axioms length
#print axioms limits
#print axioms inPart
#print axioms lower
#print axioms ordered
#print axioms select
end Wasm.Marks
