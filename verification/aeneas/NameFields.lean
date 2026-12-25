import CliText

/-! Lists of names in one word, with separators of one byte. -/
open Aeneas Aeneas.Std Result
open core.str.pattern CliText
namespace NameFields
set_option linter.unusedSimpArgs false

private theorem width_set (seps xs : List Std.U8) :
    width (seps.map ([·])) xs = if xs.head?.any (· ∈ seps) then some 1 else none := by
  cases xs with
  | nil => simp [width]
  | cons x xs =>
    induction seps with
    | nil => simp [width]
    | cons s seps ih =>
      by_cases h : s = x
      · subst h; simp [width]
      · have no : ([s] : List Std.U8).isPrefixOf (x :: xs) = false := by
          rw [List.isPrefixOf,beq_eq_false_iff_ne.mpr h,Bool.false_and]
        rw [List.map_cons,width,List.find?_cons,no]
        exact ih.trans (by simp [show ¬x = s from Ne.symm h])

private theorem skip_set (seps xs : List Std.U8) :
    xs.drop (skip (seps.map ([·])) xs) = xs.dropWhile (· ∈ seps) := by
  induction xs with
  | nil => simp
  | cons x xs ih => by_cases h : x ∈ seps <;> simp [skip,width_set,h,ih]

private theorem locate_set (seps xs : List Std.U8) :
    (locate (seps.map ([·])) xs).map (fun (i,n) => (xs.take i,xs.drop (i+n))) =
      if xs.any (· ∈ seps) then some (xs.takeWhile (· ∉ seps),(xs.dropWhile (· ∉ seps)).drop 1) else none := by
  induction xs with
  | nil => simp [locate,width_set]
  | cons x xs ih =>
    by_cases h : x ∈ seps
    · simp [locate,width_set,h]
    · rw [locate,width_set]
      simp only [List.head?_cons,Option.any_some,h,decide_false,Bool.false_eq_true,ite_false]
      cases found : locate (seps.map ([·])) xs with
      | none => simp [found] at ih; simp [h]; exact ih
      | some p =>
        rcases p with ⟨i,n⟩
        simp only [found,Option.map_some] at ih
        split at ih
        · rename_i some_
          have ih := Prod.mk.inj (Option.some.inj ih)
          simp [some_,h,Nat.succ_add,ih.1,ih.2]
        · contradiction

private theorem twice (p : Std.U8 → Bool) (xs : List Std.U8) : (xs.dropWhile p).dropWhile p = xs.dropWhile p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

/-- The nonempty fields between separators, in order. -/
def fields (seps bs : List Std.U8) : List (List Std.U8) := (bs.splitOnP (· ∈ seps)).filter (· ≠ [])

theorem fields_none (seps bs : List Std.U8) (h : bs.dropWhile (· ∈ seps) = []) : fields seps bs = [] := by
  induction bs with
  | nil => simp [fields]
  | cons b bs ih =>
    by_cases m : b ∈ seps
    · simp [m] at h
      have := ih (by simpa using h)
      simpa [fields,List.splitOnP_cons_eq_ite_modifyHead,m] using this
    · simp [m] at h

theorem fields_trim (seps bs : List Std.U8) : fields seps bs = fields seps (bs.dropWhile (· ∈ seps)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => by_cases m : b ∈ seps <;> simp [m,← ih]; simp [fields,List.splitOnP_cons_eq_ite_modifyHead,m]

private theorem fields_cut (seps bs : List Std.U8) (h : bs ≠ []) (first : bs.dropWhile (· ∈ seps) = bs) :
    fields seps bs = bs.takeWhile (· ∉ seps) :: fields seps ((bs.dropWhile (· ∉ seps)).drop 1) := by
  have cut (bs : List Std.U8) : bs.splitOnP (· ∈ seps) = bs.takeWhile (· ∉ seps) ::
      (if bs.any (· ∈ seps) then ((bs.dropWhile (· ∉ seps)).drop 1).splitOnP (· ∈ seps) else []) := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      rw [List.splitOnP_cons_eq_ite_modifyHead]
      by_cases m : b ∈ seps
      · simp [m]
      · simp only [m,decide_false,Bool.false_eq_true,ite_false]
        rw [ih]
        simp [m,List.modifyHead]
  cases bs with
  | nil => contradiction
  | cons b bs =>
    have m : b ∉ seps := by
      intro m
      have le := (List.dropWhile_suffix (l := bs) (fun x => decide (x ∈ seps))).length_le
      have := congrArg List.length first
      simp [m] at this
      omega
    rw [fields,cut,List.filter_cons_of_pos (by simp [m])]
    congr 1
    split
    · rfl
    · rename_i none_
      have : (b :: bs).dropWhile (· ∉ seps) = [] := by
        have := List.dropWhile_append_of_pos (l₂ := []) (p := fun x => decide (x ∉ seps)) (l₁ := b :: bs) (by
          intro x hx
          have := (List.any_eq_false.mp (Bool.eq_false_iff.mpr none_)) x hx
          simpa using this)
        simpa using this
      rw [this]; simp [fields]

/-- `bald_args_words::list::next_name`, for the proofs of more than one crate. -/
def nextName (list : Str) (seps : Slice Char) : Result (Option (Str × Str)) := do
  let list1 ← core.str.Str.trim_start_matches PatternSliceChar list seps
  let b ← core.str.Str.is_empty list1
  if b then ok none
  else do
    let o ← core.str.Str.split_once PatternSliceChar list1 seps
    ok (some (core.option.Option.unwrap_or o (list1,toStr "")))

/-- It takes the first nonempty field, and gives an end once there is none. -/
theorem next_field (seps : Slice Char) (sb : List Std.U8) (single : seps.val.map character = sb.map ([·])) (list : Str) :
    ∃ r, nextName list seps = ok r ∧ match r with
      | none => fields sb (bytes list) = []
      | some (a,b) => fields sb (bytes list) = bytes a :: fields sb (bytes b) ∧ (bytes b).length < (bytes list).length := by
  let rest := Str.dropBytes list (skip (seps.val.map character) (Slice.val list))
  have trimmed : bytes rest = (bytes list).dropWhile (· ∈ sb) := by
    rw [← skip_set,← single]; simp [rest,bytes,Str.dropBytes]
  have le : (bytes rest).length ≤ (bytes list).length := by
    rw [trimmed]; exact (List.dropWhile_suffix _).length_le
  have trim : core.str.Str.trim_start_matches PatternSliceChar list seps = ok rest := rfl
  have empty : core.str.Str.is_empty rest = ok (bytes rest).isEmpty := rfl
  unfold nextName
  simp only [trim,empty,bind_ok,bind_tc_ok]
  by_cases none_ : bytes rest = []
  · exact ⟨none,by simp [none_],fields_none _ _ (by rw [← trimmed,none_])⟩
  · have again : (bytes rest).dropWhile (· ∈ sb) = bytes rest := by
      rw [trimmed]; exact twice _ _
    have goal := fields_cut sb _ none_ again
    rw [trimmed,← fields_trim] at goal
    have cut := locate_set sb (bytes rest)
    have split : core.str.Str.split_once PatternSliceChar rest seps = ok ((locate (sb.map ([·])) (bytes rest)).map fun (i,k) =>
        (Str.takeBytes rest i,Str.dropBytes rest (i+k))) := by rw [← single]; rfl
    have some_ : (bytes rest).isEmpty = false := by simpa using none_
    have size : 0 < (bytes rest).length := List.length_pos_iff.mpr none_
    simp only [some_,Bool.false_eq_true,ite_false,split,bind_tc_ok]
    cases found : locate (sb.map ([·])) (bytes rest) with
    | none =>
      rw [found] at cut
      have no : (bytes rest).any (· ∈ sb) = false := by
        by_contra yes; simp only [Bool.not_eq_false] at yes; simp [yes] at cut
      have nothing : bytes (toStr "") = [] := by decide +kernel
      have none_in : ∀ x ∈ bytes rest, decide (x ∉ sb) = true := by
        intro x hx; simpa using List.any_eq_false.mp no x hx
      have take : (bytes rest).takeWhile (· ∉ sb) = bytes rest := by
        simpa using List.takeWhile_append_of_pos (l₂ := []) none_in
      have drop : (bytes rest).dropWhile (· ∉ sb) = [] := by
        simpa using List.dropWhile_append_of_pos (l₂ := []) none_in
      refine ⟨some (rest,toStr ""),by simp [core.option.Option.unwrap_or],?_,by rw [nothing]; simp; omega⟩
      rw [nothing,goal,← trimmed,take,drop,List.drop_nil]
    | some p =>
      obtain ⟨i,k⟩ := p
      rw [found] at cut
      have yes : (bytes rest).any (· ∈ sb) = true := by
        by_contra no; simp only [Bool.not_eq_true] at no; simp [no] at cut
      rw [yes,ite_eq_left rfl,Option.map_some,Option.some.injEq,Prod.mk.injEq] at cut
      have left : bytes (Str.takeBytes rest i) = (bytes rest).take i := by simp [bytes,Str.takeBytes]
      have right : bytes (Str.dropBytes rest (i+k)) = (bytes rest).drop (i+k) := by simp [bytes,Str.dropBytes]
      have shorter : ((bytes rest).drop (i+k)).length < (bytes rest).length := by
        rw [cut.2]
        have := (List.dropWhile_suffix (l := bytes rest) (fun x => decide (x ∉ sb))).length_le
        rw [List.length_drop]; omega
      refine ⟨some (Str.takeBytes rest i,Str.dropBytes rest (i+k)),by simp [core.option.Option.unwrap_or],?_,by rw [right]; omega⟩
      rw [left,right,cut.1,cut.2,goal,← trimmed]

#print axioms next_field
end NameFields
