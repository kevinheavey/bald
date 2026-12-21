import MarkTable

/-! The coordinate stream is strictly ordered across words and objects.
Its length matches the initial reserve, including empty rows. -/
open Aeneas Aeneas.Std
namespace Wasm.Marks

def row (r : Nat) (ns : List Nat) := ns.map (Prod.mk r)

def table : Nat → List Cell → List Std.U64 → List Point
  | _, [], _ => []
  | r, d :: ds, ws =>
      row r (columns 0 (block d ws)) ++ table (r+1) ds ws

def extent (ds : List Cell) := (ds.map width).sum

theorem countAppend (xs ys : List Std.U64) :
    count (xs ++ ys) = count xs + count ys := by simp [count]

theorem exactLength {ds : List Cell} {base : Nat} (ws : List Std.U64) (r : Nat)
    (cov : Cover base ds ws.length) :
    (table r ds ws).length = count (ws.drop base) := by
  induction ds generalizing r base with
  | nil => simp [show base = ws.length from cov,table,count]
  | cons d ds ih =>
    obtain ⟨rfl,tail⟩ := cov
    have split : block d ws ++ ws.drop (stop d) = ws.drop (start d) := by
      rw [block,stop,← List.drop_drop,List.take_append_drop]
    rw [table,List.length_append,row,List.length_map,length,ih _ tail,
      ← countAppend,split]

theorem upperBound {ds : List Cell} {ws : List Std.U64} (r : Nat)
    (pad : ∀ d ∈ ds, Padded d ws) :
    (table r ds ws).length ≤ extent ds := by
  induction ds generalizing r with
  | nil => simp [table]
  | cons d ds ih =>
    simp only [List.forall_mem_cons] at pad
    have here := rowBound pad.1
    have more := ih (r+1) pad.2
    rw [table,List.length_append,row,List.length_map,length]
    exact Nat.add_le_add here more

theorem room {ds : List Cell} {ws : List Std.U64} (shape : Shape ds ws) :
    count ws ≤ extent ds := by
  have size := exactLength ws 0 shape.layout
  simpa [size] using upperBound 0 shape.padding

def earlier (p q : Point) := p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2

theorem rowLower {p : Point} {r : Nat} {ds : List Cell} {ws : List Std.U64}
    (h : p ∈ table r ds ws) : r ≤ p.1 := by
  induction ds generalizing r with
  | nil => simp [table] at h
  | cons d ds ih =>
    rcases List.mem_append.mp h with head | tail
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp head
      exact le_rfl
    · exact Nat.le_of_lt (ih tail)

theorem sorted (r : Nat) (ds : List Cell) (ws : List Std.U64) :
    (table r ds ws).Pairwise earlier := by
  induction ds generalizing r with
  | nil => simp [table]
  | cons d ds ih =>
    rw [table,List.pairwise_append]
    refine ⟨?_,ih _,?_⟩
    · rw [row,List.pairwise_map]
      exact (ordered _ _).imp (fun lt => Or.inr ⟨rfl,lt⟩)
    · intro p h q t
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      exact Or.inl (rowLower t)

theorem address (ds : List Cell) (ws : List Std.U64) (r i c : Nat)
    (pad : ∀ d ∈ ds, Padded d ws) :
    (r+i,c) ∈ table r ds ws ↔ live ds ws (i,c) = true := by
  induction ds generalizing r i with
  | nil => simp [table,live]
  | cons d ds ih =>
    simp only [List.forall_mem_cons] at pad
    rw [table,List.mem_append]
    cases i with
    | zero =>
      have impossible : (r,c) ∉ table (r+1) ds ws := fun h => (Nat.not_succ_le_self r) (rowLower h)
      simp [live,row,impossible,rowMatch pad.1]
    | succ i =>
      have next := ih (r+1) i pad.2
      rw [show r + 1 + i = r + i.succ by omega] at next
      simp [row,next,live]

#print axioms countAppend
#print axioms exactLength
#print axioms upperBound
#print axioms room
#print axioms rowLower
#print axioms sorted
#print axioms address
end Wasm.Marks
