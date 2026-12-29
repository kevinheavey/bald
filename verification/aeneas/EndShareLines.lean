import Mathlib.Data.List.Basic

/-! A table of names, each with a zero after it. A name that ends the one before shares its bytes. -/
namespace EndShareLines
variable {α : Type} [DecidableEq α]

/-- Whether a name brings its own bytes. -/
def owns (before : Option (List α)) (name : List α) : Bool :=
  match before with
  | none => true
  | some b => !name.isSuffixOf b

/-- The bytes that these names add after `before`. -/
def packed (zero : α) (before : Option (List α)) : List (List α) → List α
  | [] => []
  | n :: ns => (if owns before n then n ++ [zero] else []) ++ packed zero (some n) ns

/-- The name before what follows `ns`. -/
def last (before : Option (List α)) (ns : List (List α)) : Option (List α) := ns.getLast?.or before

omit [DecidableEq α] in
theorem last_cons (before : Option (List α)) (n : List α) (ns : List (List α)) : last before (n :: ns) = last (some n) ns := by
  unfold last
  cases ns with
  | nil => rfl
  | cons m ms => rw [List.getLast?_cons_cons]; cases h : (m :: ms).getLast? <;> simp_all

theorem packed_append (zero : α) (before : Option (List α)) (xs ys : List (List α)) :
    packed zero before (xs ++ ys) = packed zero before xs ++ packed zero (last before xs) ys := by
  induction xs generalizing before with
  | nil => simp [packed, last]
  | cons n ns ih => rw [List.cons_append, packed, packed, ih, last_cons, List.append_assoc]

/-- **Each name ends what is packed up to it,** also if it has no bytes of its own. -/
theorem ends (zero : α) (ns : List (List α)) (n : List α) : ∃ front, packed zero none (ns ++ [n]) = front ++ n ++ [zero] := by
  generalize back : ns.reverse = rs
  obtain rfl : ns = rs.reverse := by rw [← back, List.reverse_reverse]
  clear back
  induction rs generalizing n with
  | nil => exact ⟨[], by simp [packed, owns]⟩
  | cons m rs ih =>
    rw [packed_append]
    have : last none (m :: rs).reverse = some m := by simp [last]
    rw [this]
    simp only [packed, List.append_nil]
    cases own : owns (some m) n with
    | true => exact ⟨packed zero none (m :: rs).reverse, by simp⟩
    | false =>
      obtain ⟨front, h⟩ := ih m
      obtain ⟨more, rfl⟩ : n <:+ m := by simpa [owns] using own
      exact ⟨front ++ more, by simp [h]⟩

/-- Where a name starts in the table of all: before its zero, which is the last byte so far. -/
theorem place (zero : α) (ns : List (List α)) {j : Nat} {n : List α} (at_ : ns[j]? = some n) {size : Nat}
    (is : size = (packed zero none (ns.take (j+1))).length) :
    n.length+1 ≤ size ∧ ((packed zero none ns).drop (size-1-n.length)).take (n.length+1) = n ++ [zero] := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have split : ns.take (j+1) = ns.take j ++ [n] := by rw [List.take_add_one, at_]; rfl
  obtain ⟨front, h⟩ := ends zero (ns.take j) n
  rw [split] at is
  have all : packed zero none ns = (front ++ n ++ [zero]) ++ packed zero (last none (ns.take j ++ [n])) (ns.drop (j+1)) := by
    conv_lhs => rw [← List.take_append_drop (j+1) ns, split, packed_append, h]
  have : size = front.length+n.length+1 := by rw [is, h]; simp; omega
  subst this
  refine ⟨by omega, ?_⟩
  rw [all, show front.length+n.length+1-1-n.length = front.length by omega, List.append_assoc front, List.append_assoc front,
    List.drop_left, List.take_left' (by simp)]

/-! ### Words of eight bytes, from the end -/

/-- Lists by their first difference, a shorter one before those that go on from it. -/
def lex : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => if a < b then .lt else if b < a then .gt else lex as bs

theorem lex_swap : ∀ a b, lex a b = .lt ↔ lex b a = .gt
  | [], [] => by simp [lex]
  | [], _ :: _ => by simp [lex]
  | _ :: _, [] => by simp [lex]
  | a :: as, b :: bs => by
    have := lex_swap as bs
    unfold lex
    split
    · next h => simp [show ¬ b < a by omega]
    · split
      · simp
      · exact this

theorem lex_trans : ∀ a b c, lex b a ≠ .lt → lex c b ≠ .lt → lex c a ≠ .lt
  | [], b, c, h, k => by cases c <;> simp [lex]
  | a :: as, [], c, h, k => by simp [lex] at h
  | a :: as, b :: bs, [], h, k => by simp [lex] at k
  | a :: as, b :: bs, c :: cs, h, k => by
    have ih := lex_trans as bs cs
    unfold lex at h k ⊢
    split at h
    · exact absurd rfl h
    split at k
    · exact absurd rfl k
    rw [ite_eq_right (by omega)]
    split
    · simp
    · rw [ite_eq_right (by omega)] at h
      rw [ite_eq_right (by omega)] at k
      exact ih h k

end EndShareLines
