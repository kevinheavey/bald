import SplitChar
import PeLinkReserved
import Aeneas

/-! How the claim takes the name of a file apart, on lists of characters: the library and its member, and what is behind the last slash. -/
open PeLink
namespace AutoOrigin

theorem slash (x : String) : x.splitOn "/" = (x.toList.splitOnP (· == '/')).map String.ofList := SplitChar.split_char (by decide) (by decide) (by decide) (by decide) (by decide) x
theorem dot (x : String) : x.splitOn "." = (x.toList.splitOnP (· == '.')).map String.ofList := SplitChar.split_char (by decide) (by decide) (by decide) (by decide) (by decide) x
theorem open_ (x : String) : x.splitOn "(" = (x.toList.splitOnP (· == '(')).map String.ofList := SplitChar.split_char (by decide) (by decide) (by decide) (by decide) (by decide) x

variable {c : Char}

theorem none_ {l : List Char} (h : c ∉ l) : l.splitOnP (· == c) = [l] := List.splitOnP_eq_singleton fun x hx => by simp; rintro rfl; exact h hx
theorem first_ {a b : List Char} (h : c ∉ a) : (a ++ c :: b).splitOnP (· == c) = a :: b.splitOnP (· == c) :=
  List.splitOnP_append_cons_of_forall_mem (fun x hx => beq_eq_false_iff_ne.mpr (by rintro rfl; exact h hx)) c (by simp) b
theorem some_ (l : List Char) : l.splitOnP (· == c) ≠ [] := List.splitOnP_ne_nil _ _
theorem last_ {a b : List Char} (h : c ∉ b) : (a ++ c :: b).splitOnP (· == c) = a.splitOnP (· == c) ++ [b] := by
  induction a with
  | nil => rw [List.nil_append,show c :: b = [] ++ c :: b from rfl,first_ (by simp),none_ h]; simp [List.splitOnP_nil]
  | cons x a ih =>
    by_cases e : x = c
    · subst e
      rw [List.cons_append,show x :: (a ++ x :: b) = [] ++ x :: (a ++ x :: b) from rfl,first_ (by simp),ih,show x :: a = [] ++ x :: a from rfl,first_ (by simp)]; rfl
    · rw [List.cons_append,List.splitOnP_cons_eq_ite_modifyHead,List.splitOnP_cons_eq_ite_modifyHead,ih]
      simp only [beq_eq_false_iff_ne.mpr e,Bool.false_eq_true,ite_false]
      cases s : a.splitOnP (· == c) with
      | nil => exact absurd s (some_ a)
      | cons => rfl

theorem back (l : List Char) (sep : String) (is : sep.toList = [c]) : sep.intercalate ((l.splitOnP (· == c)).map String.ofList) = String.ofList l := by
  have join : ∀ xs : List (List Char), sep.intercalate (xs.map String.ofList) = String.ofList ([c].intercalate xs) := by
    intro xs
    induction xs with
    | nil => simp
    | cons a xs ih =>
      cases xs with
      | nil => simp
      | cons b xs =>
        simp only [List.map_cons] at ih ⊢
        rw [String.intercalate_cons_cons,ih,List.intercalate_cons_cons]
        apply String.ext
        simp [is]
  rw [join]
  exact congrArg _ (List.intercalate_splitOn c)

/-- What is behind the last slash. -/
def fileName (path : String) : String := (path.splitOn "/").getLast!

theorem name_plain {l : List Char} (h : '/' ∉ l) : fileName (String.ofList l) = String.ofList l := by
  unfold fileName; rw [slash,String.toList_ofList,none_ h]; rfl
theorem name_last {a b : List Char} (h : '/' ∉ b) : fileName (String.ofList (a ++ '/' :: b)) = String.ofList b := by
  unfold fileName; rw [slash,String.toList_ofList,last_ h]; simp [List.getLast!_eq_getLast?_getD]

theorem ends {l : List Char} : (String.ofList l).endsWith ")" = decide (l.getLast? = some ')') := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  show (String.ofList l).toSlice.endsWith ")" = true ↔ _
  rw [String.Slice.endsWith_string_iff,String.copy_toSlice,List.getLast?_eq_some_iff]
  simp only [String.toList_ofList]
  exact ⟨fun ⟨a,h⟩ => ⟨a,h.symm⟩,fun ⟨a,h⟩ => ⟨a,h.symm⟩⟩

theorem origin_plain {l : List Char} (h : l.getLast? = some ')' → '(' ∉ l) : origin (String.ofList l) = (none,String.ofList l) := by
  unfold origin
  rw [ends]
  by_cases e : l.getLast? = some ')'
  · simp [open_,none_ (h e)]
  · simp [e]
theorem origin_member {a b : List Char} (h : '(' ∉ b) : origin (String.ofList (a ++ '(' :: (b ++ [')']))) = (some (String.ofList a),String.ofList b) := by
  unfold origin
  rw [ends,open_,String.toList_ofList,last_ (by simp [h])]
  have one : 1 < ((a.splitOnP (· == '(') ++ [b ++ [')']]).map String.ofList).length := by
    have := List.length_pos_of_ne_nil (some_ (c := '(') a)
    simp; omega
  have last : (a ++ '(' :: (b ++ [')'])).getLast? = some ')' := by
    rw [show a ++ '(' :: (b ++ [')']) = (a ++ '(' :: b) ++ [')'] by simp]; exact List.getLast?_concat
  rw [ite_eq_left (by simpa [last] using one),List.map_append]
  simp only [List.map_cons,List.map_nil,List.dropLast_concat,back (c := '(') a "(" (by decide)]
  refine Prod.ext rfl ?_
  apply String.toList_inj.mp
  simp [List.getLast!_eq_getLast?_getD,String.toList_copy_dropEnd]

/-- What is in front of the first dot. -/
theorem lib_plain {l : List Char} (h : '.' ∉ l) : (String.ofList l).splitOn "." = [String.ofList l] := by rw [dot,String.toList_ofList,none_ h]; rfl
theorem lib_first {a b : List Char} (h : '.' ∉ a) : ∃ y ys, (String.ofList (a ++ '.' :: b)).splitOn "." = String.ofList a :: y :: ys := by
  rw [dot,String.toList_ofList,first_ h]
  cases e : b.splitOnP (· == '.') with
  | nil => exact absurd e (some_ b)
  | cons y ys => exact ⟨_,_,rfl⟩
end AutoOrigin
