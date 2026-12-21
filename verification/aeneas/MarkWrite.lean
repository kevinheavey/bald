import MarkCard
import MarkLayout

/-! A successful insertion can affect only the word owned by the
specified row. Its population changes by the insertion result. -/
open Aeneas Aeneas.Std
namespace Wasm.Marks

def addBit (w : Std.U64) (c : Nat) : Std.U64 := ⟨w.bv ||| single (c%64)⟩

def changeBit (ws : List Std.U64) (d : Cell) (c : Nat) (w : Std.U64) :=
  ws.set (index d c) (addBit w c)

theorem sameCell {w : Std.U64} {c : Nat} (on : w.bv.getLsbD (c%64) = true) :
    addBit w c = w :=
  (UScalar.eq_equiv_bv_eq _ _).mpr (sameWord _ _ (by omega) on)

theorem recompute {ws : List Std.U64} {j : Nat} {w : Std.U64}
    (get : ws[j]? = some w) (c : Nat) :
    count (ws.set j (addBit w c)) = count ws + (!w.bv.getLsbD (c%64)).toNat := by
  induction ws generalizing j with
  | nil => simp at get
  | cons x xs ih =>
    cases j with
    | zero =>
      simp at get
      subst x
      cases h : w.bv.getLsbD (c%64) with
      | true => simp [sameCell h]
      | false =>
        have inc : (hot (addBit w c).bv).length = (hot w.bv).length+1 :=
          increment _ _ (by omega) h
        simp [count,inc]
        omega
    | succ j =>
      have tail := ih (j := j) get
      simp [count] at tail ⊢
      omega

structure Target (ds : List Cell) (ws : List Std.U64) (p : Point) (d : Cell) (w : Std.U64) : Prop where
  shape : Shape ds ws
  slot : ds[p.1]? = some d
  inside : p.2 < width d
  current : ws[index d p.2]? = some w

variable {ds : List Cell} {ws : List Std.U64} {p : Point} {d : Cell} {w : Std.U64}

theorem Target.read (h : Target ds ws p d w) :
    live ds ws p = w.bv.getLsbD (p.2%64) := by
  simp [live,h.slot,test,h.inside,h.current]

theorem Target.cover (h : Target ds ws p d w) {j k : Nat} {e : Cell}
    (atJ : ds[j]? = some e) (within : k < span (width e))
    (same : index d p.2 = start e + k) : p.1 = j ∧ d = e := by
  have pair := window h.inside
  have overlap : start d < stop e ∧ start e < stop d := by
    unfold stop at *
    omega
  have eq := h.shape.layout.unique h.slot atJ overlap
  exact ⟨eq,Option.some.inj (h.slot.symm.trans (by rwa [eq]))⟩

theorem Target.preserves (h : Target ds ws p d w) :
    Shape ds (changeBit ws d p.2 w) := by
  refine ⟨by simpa [changeBit] using h.shape.layout,?_⟩
  intro e stored k x valid get i on
  unfold changeBit at get
  have fit := (window h.inside).2.trans_le (h.shape.fits (List.mem_of_getElem? h.slot))
  by_cases same : index d p.2 = start e + k
  · obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp stored
    obtain ⟨_,rfl⟩ := h.cover atJ valid same
    rw [← same,List.getElem?_set_self fit] at get
    have old : ws[start d+k]? = some w := same ▸ h.current
    have offset : k = p.2/64 := by unfold index at same; omega
    replace get := Option.some.inj get
    subst x
    rcases (marked w.bv (p.2%64) i (by omega)).mp on with kept | new
    · exact h.shape.padding d stored k w valid old i kept
    · have := h.inside
      omega
  · rw [List.getElem?_set_ne same] at get
    exact h.shape.padding e stored k x valid get i on

#print axioms sameCell
#print axioms recompute
#print axioms Target.read
#print axioms Target.cover
#print axioms Target.preserves
end Wasm.Marks
