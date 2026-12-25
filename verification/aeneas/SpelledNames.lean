import NameText

/-! Many names in one table of strings. Later strings go behind them, so each name stays where it is. -/
open Aeneas Aeneas.Std
open NameText (Named)
namespace SpelledNames

theorem grown {strings : List Std.U8} {place : Nat} {text : List Nat} (h : Named strings place text) (more : List Std.U8) : Named (strings ++ more) place text := by
  obtain ⟨rest,is,clean⟩ := h
  have inside : place ≤ strings.length := by
    by_contra no
    rw [List.drop_eq_nil_of_le (by omega)] at is
    simp at is
  refine ⟨rest ++ more.map UScalar.val,?_,clean⟩
  rw [List.drop_append_of_le_length inside,List.map_append,is]
  simp

/-- Each of these places has its text. -/
structure Spelled (strings : List Std.U8) (places : List Std.U32) (texts : List (List Nat)) : Prop where
  count : places.length = texts.length
  each : ∀ (i : Nat) place text, places[i]? = some place → texts[i]? = some text → Named strings place.val text

theorem Spelled.grown {strings : List Std.U8} {places : List Std.U32} {texts : List (List Nat)} (h : Spelled strings places texts) (more : List Std.U8) :
    Spelled (strings ++ more) places texts := ⟨h.count,fun i p t a b => SpelledNames.grown (h.each i p t a b) more⟩

theorem Spelled.join {strings : List Std.U8} {p q : List Std.U32} {a b : List (List Nat)} (one : Spelled strings p a) (two : Spelled strings q b) :
    Spelled strings (p ++ q) (a ++ b) := by
  refine ⟨by simp [one.count,two.count],fun i place text x y => ?_⟩
  by_cases lt : i < p.length
  · rw [List.getElem?_append_left lt] at x
    rw [List.getElem?_append_left (by rw [← one.count]; exact lt)] at y
    exact one.each i place text x y
  · rw [List.getElem?_append_right (by omega)] at x
    rw [List.getElem?_append_right (by rw [← one.count]; omega),← one.count] at y
    exact two.each _ place text x y

#print axioms grown
end SpelledNames
