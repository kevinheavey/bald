import WasmCut

/-! Edits record signed byte savings, including negative savings when
a body grows. The search table stores their cumulative totals at
the same input endpoints. Equal endpoints are allowed. -/
open Aeneas Aeneas.Std
namespace Wasm.Shift

abbrev Row := Std.Usize × Std.I64
abbrev Edit := Std.Usize × Int

def sorted (rows : List Row) := rows.Pairwise (fun x y => x.1.val ≤ y.1.val)

def active {α : Type} (arg : Std.I64) (r : Std.Usize × α) :=
  decide ((r.1.val : Int) ≤ arg.val)

def savings (arg : Std.I64) (edits : List Edit) :=
  ((edits.filter (active arg)).map Prod.snd).sum

def latest (arg : Std.I64) (rows : List Row) :=
  (Cut.latest (active arg) rows).map Prod.snd

inductive Totals : Int → List Edit → List Row → Prop where
  | nil (z) : Totals z [] []
  | cons {z i d edits rows} {c : Std.I64} (sum : c.val = z + d)
      (rest : Totals c.val edits rows) :
      Totals z ((i,d) :: edits) ((i,c) :: rows)

def changes (z : Int) : List Row → List Edit
  | [] => []
  | (i,c) :: rows => (i,c.val-z) :: changes c.val rows

theorem differences (z : Int) (rows : List Row) : Totals z (changes z rows) rows := by
  induction rows generalizing z with
  | nil => exact Totals.nil _
  | cons r rows ih =>
    obtain ⟨i,c⟩ := r
    exact Totals.cons (by omega) (ih _)

theorem ordered (arg : Std.I64) {rows : List Row} (order : sorted rows) :
    Cut.monotone (active arg) rows := by
  apply List.Pairwise.imp _ order
  intro x y le h
  have := of_decide_eq_true h
  exact decide_eq_true (by omega)

private theorem skip {arg : Std.I64} {z : Int} {edits : List Edit} {rows : List Row}
    (sums : Totals z edits rows) (later : ∀ r ∈ rows, active arg r = false) :
    savings arg edits = 0 ∧ latest arg rows = none := by
  have : edits.filter (active arg) = [] := by
    induction sums with
    | nil => rfl
    | @cons z i d edits rows c eq rest ih =>
      rw [List.forall_mem_cons] at later
      have miss : active arg (i,d) = false := later.1
      simp [miss,ih later.2]
  have empty : rows.filter (active arg) = [] := List.filter_eq_nil_iff.mpr (by simpa using later)
  simp [savings,latest,Cut.latest,this,empty]

theorem sum (arg : Std.I64) {z : Int} {edits : List Edit} {rows : List Row}
    (sums : Totals z edits rows) (order : sorted rows) :
    ((latest arg rows).map IScalar.val).getD z = z + savings arg edits := by
  induction sums with
  | nil => simp [savings,latest,Cut.latest]
  | @cons z i d edits rows c eq rest ih =>
    cases atI : active arg (i,c) with
    | false =>
      have later : ∀ r ∈ (i,c)::rows, active arg r = false := by
        rw [List.forall_mem_cons]
        refine ⟨atI,?_⟩
        intro r m
        have lt := (List.pairwise_cons.mp order).1 r m
        change i.val ≤ r.1.val at lt
        simp only [active,decide_eq_false_iff_not] at atI ⊢
        omega
      obtain ⟨noneHere,zero⟩ := skip (Totals.cons eq rest) later
      simp [zero,noneHere]
    | true =>
      have atD : active arg (i,d) = true := atI
      have tail := ih (List.pairwise_cons.mp order).2
      have s : savings arg ((i,d)::edits) = d + savings arg edits := by
        simp [savings,atD]
      rw [s,← add_assoc,← eq,← tail]
      simp only [latest,Cut.latest,List.filter_cons,atI,↓reduceIte]
      cases rows.filter (active arg) <;> simp [List.getLast?_eq_some_getLast]

#print axioms differences
#print axioms ordered
#print axioms sum
end Wasm.Shift
