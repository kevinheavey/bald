import MarkGeometry

/-! An independently addressed point reads one word. The materializer
instead traverses the slice assigned to its row. Zero padding makes
these two observations agree right up to the end of the last word. -/
open Aeneas Aeneas.Std
namespace Wasm.Marks

def block (d : Cell) (ws : List Std.U64) :=
  (ws.drop (start d)).take (span (width d))

theorem blockLength {d : Cell} {ws : List Std.U64} (fits : stop d ≤ ws.length) :
    (block d ws).length = span (width d) := by
  unfold stop at fits
  simp [block]
  omega

theorem blockRead (d : Cell) (ws : List Std.U64) (j : Nat) (w : Std.U64) :
    (block d ws)[j]? = some w ↔ j < span (width d) ∧ ws[start d+j]? = some w := by
  simp [block,List.getElem?_take]

def test (ws : List Std.U64) (d : Cell) (c : Nat) :=
  decide (c < width d) &&
    match ws[index d c]? with
    | none => false
    | some w => w.bv.getLsbD (c%64)

def live (ds : List Cell) (ws : List Std.U64) (q : Point) :=
  match ds[q.1]? with
  | none => false
  | some d => test ws d q.2

def legal (ds : List Cell) (q : Point) :=
  ∃ d, ds[q.1]? = some d ∧ q.2 < width d

theorem trueAt (d : Cell) (ws : List Std.U64) (c : Nat) :
    test ws d c = true ↔ c < width d ∧
      ∃ w, ws[index d c]? = some w ∧ w.bv.getLsbD (c%64) = true := by
  unfold test
  cases ws[index d c]? <;> simp

theorem rowMatch {d : Cell} {ws : List Std.U64} (pad : Padded d ws) (c : Nat) :
    c ∈ columns 0 (block d ws) ↔ test ws d c = true := by
  rw [select,trueAt]
  constructor
  · rintro ⟨j,w,get,atJ,on⟩
    obtain ⟨small,hit⟩ := (blockRead d ws j w).mp get
    have upper := pad j w small hit (c%64) ((mem _ _).mpr ⟨by omega,on⟩)
    exact ⟨by omega,w,by rwa [index,show c/64 = j by omega],on⟩
  · rintro ⟨inside,w,hit,on⟩
    have small : c/64 < span (width d) := by unfold span; omega
    exact ⟨c/64,w,(blockRead d ws _ w).mpr ⟨small,hit⟩,by omega,on⟩

theorem rowBound {d : Cell} {ws : List Std.U64} (pad : Padded d ws) :
    count (block d ws) ≤ width d := by
  have subset : columns 0 (block d ws) ⊆ List.range (width d) := by
    intro c h
    exact List.mem_range.mpr ((trueAt _ _ _).mp ((rowMatch pad c).mp h)).1
  have size := List.Nodup.length_le_of_subset (ordered _ _).nodup subset
  simpa [length] using size

theorem validQuery {ds : List Cell} {ws : List Std.U64} {q : Point}
    (yes : live ds ws q = true) : legal ds q := by
  unfold live at yes
  cases h : ds[q.1]? <;> rw [h] at yes
  · contradiction
  · exact ⟨_,h,((trueAt _ _ _).mp yes).1⟩

#print axioms blockLength
#print axioms blockRead
#print axioms trueAt
#print axioms rowMatch
#print axioms rowBound
#print axioms validQuery
end Wasm.Marks
