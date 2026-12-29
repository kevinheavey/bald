import PeParts

/-! Bytes in order are names in order, and different bytes are different names. -/
open Aeneas Aeneas.Std Result
open PeParts (spelled)
namespace SpelledOrder

private theorem byte_code (b : Std.U8) : (Char.ofNat b.val).toNat = b.val := by
  have : b.val < 256 := b.hmax
  rw [Char.toNat_ofNat,ite_eq_left (by simp only [Nat.isValidChar]; omega)]

theorem byte_less (a b : Std.U8) : Char.ofNat a.val < Char.ofNat b.val ↔ a.val < b.val := by
  rw [Char.lt_def,UInt32.lt_iff_toNat_lt]
  change (Char.ofNat a.val).toNat < (Char.ofNat b.val).toNat ↔ _
  rw [byte_code,byte_code]

theorem byte_same {a b : Std.U8} (h : Char.ofNat a.val = Char.ofNat b.val) : a = b := by
  have := congrArg Char.toNat h
  rw [byte_code,byte_code] at this
  scalar_tac

theorem spelled_inj {x y : List Std.U8} (h : spelled x = spelled y) : x = y := by
  have := congrArg String.toList h
  simp only [spelled,String.toList_ofList] at this
  exact List.map_injective_iff.mpr (fun _ _ => byte_same) this

/-- How two lists of bytes compare. -/
def order : List Std.U8 → List Std.U8 → Ordering
  | [],[] => .eq
  | [],_ => .lt
  | _,[] => .gt
  | a :: x,b :: y => if a = b then order x y else compare a.val b.val

theorem order_eq : ∀ x y : List Std.U8, order x y = .eq ↔ x = y
  | [],[] => by simp [order]
  | [],_ :: _ => by simp [order]
  | _ :: _,[] => by simp [order]
  | a :: x,b :: y => by
    by_cases eq : a = b
    · simp [order,eq,order_eq x y]
    · have ne : a.val ≠ b.val := fun h => eq (by scalar_tac)
      simp [order,eq,ne]

theorem order_lt : ∀ x y : List Std.U8, order x y = .lt ↔ spelled x < spelled y := by
  have chars : ∀ x y : List Std.U8, order x y = .lt ↔ x.map (fun b => Char.ofNat b.val) < y.map (fun b => Char.ofNat b.val) := by
    intro x
    induction x with
    | nil => intro y; cases y <;> simp [order]
    | cons a x ih =>
      intro y
      cases y with
      | nil => simp [order]
      | cons b y =>
        by_cases eq : a = b
        · subst eq
          simp [order,ih]
        · have : Char.ofNat a.val ≠ Char.ofNat b.val := fun h => eq (byte_same h)
          simp only [order,eq,ite_false,List.map_cons,List.cons_lt_cons_iff,byte_less,this,false_and,or_false]
          exact Nat.compare_eq_lt
  intro x y
  rw [chars,← String.toList_lt_toList_iff]
  simp only [spelled,String.toList_ofList]

#print axioms order_eq
#print axioms order_lt
#print axioms spelled_inj
end SpelledOrder
