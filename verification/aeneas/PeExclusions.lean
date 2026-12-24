import ArgsParsePe
import CliText

/-! The names of `--exclude-symbols` and `--exclude-modules-for-implib`: the fields between separators,
without the empty ones. LLD's MinGW driver keeps a colon in a name. -/
open Aeneas Aeneas.Std Result bald_args_parse_pe
open core.str.pattern CliText
namespace PeExclusions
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

/-- Take names until the list ends, at most `n` of them. -/
def names (seps : Slice Char) : Nat → Str → Result (List Str)
  | 0, _ => ok []
  | n + 1, list => do
    let first ← next_exclusion list seps
    match first with
    | none => ok []
    | some (name1,rest) => do
      let more ← names seps n rest
      ok (name1 :: more)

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

theorem all_names (seps : Slice Char) (sb : List Std.U8) (single : seps.val.map character = sb.map ([·])) (n : Nat) (list : Str)
    (enough : (bytes list).length < n) :
    ∃ found, names seps n list = ok found ∧ found.map bytes = fields sb (bytes list) := by
  induction n generalizing list with
  | zero => omega
  | succ n ih =>
    let rest := Str.dropBytes list (skip (seps.val.map character) (Slice.val list))
    have trimmed : bytes rest = (bytes list).dropWhile (· ∈ sb) := by
      rw [← skip_set,← single]; simp [rest,bytes,Str.dropBytes]
    have le : (bytes rest).length ≤ (bytes list).length := by
      rw [trimmed]; exact (List.dropWhile_suffix _).length_le
    have trim : core.str.Str.trim_start_matches PatternSliceChar list seps = ok rest := rfl
    have empty : core.str.Str.is_empty rest = ok (bytes rest).isEmpty := rfl
    unfold names next_exclusion
    simp only [trim,empty,bind_ok,bind_tc_ok]
    by_cases none_ : bytes rest = []
    · refine ⟨[],by simp [none_],?_⟩
      rw [fields_none]; · rfl
      · rw [← trimmed,none_]
    · have again : (bytes rest).dropWhile (· ∈ sb) = bytes rest := by
        rw [trimmed]; exact twice _ _
      have goal := fields_cut sb _ none_ again
      rw [trimmed,← fields_trim] at goal
      have cut := locate_set sb (bytes rest)
      have split : core.str.Str.split_once PatternSliceChar rest seps = ok ((locate (sb.map ([·])) (bytes rest)).map fun (i,k) =>
          (Str.takeBytes rest i,Str.dropBytes rest (i+k))) := by rw [← single]; rfl
      have some_ : (bytes rest).isEmpty = false := by simpa using none_
      simp only [some_,Bool.false_eq_true,ite_false,split,bind_tc_ok]
      cases found : locate (sb.map ([·])) (bytes rest) with
      | none =>
        rw [found] at cut
        have no : (bytes rest).any (· ∈ sb) = false := by
          by_contra yes; simp only [Bool.not_eq_false] at yes; simp [yes] at cut
        have size : 0 < (bytes rest).length := List.length_pos_iff.mpr none_
        have nothing : bytes (toStr "") = [] := by decide +kernel
        obtain ⟨more,run,is⟩ := ih (toStr "") (by rw [nothing]; simp; omega)
        have none_in : ∀ x ∈ bytes rest, decide (x ∉ sb) = true := by
          intro x hx; simpa using List.any_eq_false.mp no x hx
        have take : (bytes rest).takeWhile (· ∉ sb) = bytes rest := by
          simpa using List.takeWhile_append_of_pos (l₂ := []) none_in
        have drop : (bytes rest).dropWhile (· ∉ sb) = [] := by
          simpa using List.dropWhile_append_of_pos (l₂ := []) none_in
        refine ⟨rest :: more,by simp [core.option.Option.unwrap_or,run],?_⟩
        rw [List.map_cons,is,nothing,goal,← trimmed,take,drop,List.drop_nil]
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
          have : 0 < (bytes rest).length := List.length_pos_iff.mpr none_
          rw [List.length_drop]; omega
        obtain ⟨more,run,is⟩ := ih (Str.dropBytes rest (i+k)) (by rw [right]; omega)
        refine ⟨Str.takeBytes rest i :: more,by simp [core.option.Option.unwrap_or,run],?_⟩
        rw [List.map_cons,is,left,right,cut.1,cut.2,goal,← trimmed]

/-- LLD's MinGW driver separates names by commas alone, the other drivers also by colons. -/
def separators (lld : Bool) : List Std.U8 := if lld then [44#u8] else [44#u8,58#u8]

/-- Taking the next name until none is left gives every nonempty field, in order, for lists of any length. -/
theorem names_exact (lld : Bool) (list : Str) :
    ∃ seps found, exclusion_separators lld = ok seps ∧ names seps ((bytes list).length + 1) list = ok found ∧
      found.map bytes = fields (separators lld) (bytes list) := by
  have comma : character ',' = [44#u8] := by decide +kernel
  have colon : character ':' = [58#u8] := by decide +kernel
  cases lld with
  | true =>
    obtain ⟨found,run,is⟩ := all_names (Array.to_slice (Array.make 1#usize [','])) (separators true)
      (by simp [separators,comma,Array.to_slice,Array.make]) _ list (Nat.lt_succ_self _)
    exact ⟨_,found,rfl,run,is⟩
  | false =>
    obtain ⟨found,run,is⟩ := all_names (Array.to_slice (Array.make 2#usize [',',':'])) (separators false)
      (by simp [separators,comma,colon,Array.to_slice,Array.make]) _ list (Nat.lt_succ_self _)
    exact ⟨_,found,rfl,run,is⟩

#print axioms names_exact
end PeExclusions
