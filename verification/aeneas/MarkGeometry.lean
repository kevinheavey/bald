import MarkColumns

/-! Each row owns the indicated number of consecutive words. Empty
rows may share a base with the next object. They own no words. -/
open Aeneas Aeneas.Std
namespace Wasm.Marks

def span (n : Nat) := (n + 63) / 64
def start (d : Cell) := d.1.val
def width (d : Cell) := d.2.val
def stop (d : Cell) := start d + span (width d)
def index (d : Cell) (c : Nat) := start d + c/64

theorem window {d : Cell} {c : Nat} (h : c < width d) :
    start d ≤ index d c ∧ index d c < stop d := by
  unfold index stop span
  omega

def Cover : Nat → List Cell → Nat → Prop
  | base, [], total => base = total
  | base, d :: ds, total => start d = base ∧ Cover (stop d) ds total

theorem Cover.bounds {base total : Nat} {ds : List Cell} (valid : Cover base ds total) :
    base ≤ total ∧ ∀ d ∈ ds, base ≤ start d ∧ stop d ≤ total := by
  induction ds generalizing base with
  | nil => simp [Cover] at valid; simp [valid]
  | cons d ds ih =>
    obtain ⟨rfl,tail⟩ := valid
    have ⟨bound,rest⟩ := ih tail
    have wide : start d ≤ stop d := Nat.le_add_right _ _
    refine ⟨wide.trans bound,?_⟩
    intro e mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨le_rfl,bound⟩
    · exact ⟨wide.trans (rest e h).1,(rest e h).2⟩

theorem Cover.ordered {base total : Nat} {ds : List Cell} (valid : Cover base ds total) :
    ds.Pairwise (fun d e => stop d ≤ start e) := by
  induction ds generalizing base with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨_,tail⟩ := valid
    exact List.pairwise_cons.mpr ⟨fun e h => (tail.bounds.2 e h).1,ih tail⟩

theorem Cover.unique {base total i j : Nat} {ds : List Cell} {d e : Cell}
    (valid : Cover base ds total)
    (left : ds[i]? = some d) (right : ds[j]? = some e)
    (overlap : start d < stop e ∧ start e < stop d) : i = j := by
  obtain ⟨li,rfl⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨lj,rfl⟩ := List.getElem?_eq_some_iff.mp right
  have order := List.pairwise_iff_getElem.mp valid.ordered
  by_cases lt : i < j
  · exact (Nat.not_le_of_gt overlap.2 (order i j li lj lt)).elim
  by_cases gt : j < i
  · exact (Nat.not_le_of_gt overlap.1 (order j i lj li gt)).elim
  omega

def Padded (d : Cell) (ws : List Std.U64) : Prop :=
  ∀ j w, j < span (width d) → ws[start d+j]? = some w →
    ∀ i ∈ hot w.bv, j*64 + i < width d

structure Shape (ds : List Cell) (ws : List Std.U64) : Prop where
  layout : Cover 0 ds ws.length
  padding : ∀ d ∈ ds, Padded d ws

theorem Shape.fits {ds : List Cell} {ws : List Std.U64} (shape : Shape ds ws)
    {d : Cell} (mem : d ∈ ds) : stop d ≤ ws.length :=
  (shape.layout.bounds.2 d mem).2

theorem Shape.word {ds : List Cell} {ws : List Std.U64} (shape : Shape ds ws)
    {d : Cell} (mem : d ∈ ds) (c : Nat) (inside : c < width d) :
    ∃ w, ws[index d c]? = some w := by
  have fit := (window inside).2.trans_le (shape.fits mem)
  exact ⟨ws[index d c],List.getElem?_eq_getElem fit⟩

#print axioms window
#print axioms Cover.bounds
#print axioms Cover.ordered
#print axioms Cover.unique
#print axioms Shape.fits
#print axioms Shape.word
end Wasm.Marks
