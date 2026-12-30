import MachoNameMaps

/-! A map from names to numbers of libraries. Name 1 gets library 10, name 3 library 30 and then 31, and name 1 goes again. -/
open Aeneas Aeneas.Std Result bald_macho_name_map
namespace MachoNameMapExample
open MachoNameMaps

def none_ : NameMap Nat := { slots := .new _, entries := .new _ }

theorem fresh : Fits none_ := ⟨fun n s h => by simp [none_] at h,fun i n v h => by simp [none_] at h⟩

/-- The map has at most as many entries as names below 4. -/
theorem few {m : NameMap Nat} (fits : Fits m) (low : ∀ n v, Has m n v → n.val < 4) : m.entries.val.length ≤ 4 := by
  have once : (m.entries.val.map (·.1.val)).Nodup := by
    rw [List.nodup_iff_injective_get]
    intro ⟨i,hi⟩ ⟨j,hj⟩ e
    simp only [List.length_map] at hi hj
    simp only [List.get_eq_getElem,List.getElem_map] at e
    have e := UScalar.eq_of_val_eq e
    have a : m.entries.val[i]? = some ((m.entries.val[i]).1,(m.entries.val[i]).2) := List.getElem?_eq_getElem hi
    have b : m.entries.val[j]? = some ((m.entries.val[i]).1,(m.entries.val[j]).2) := by rw [e]; exact List.getElem?_eq_getElem hj
    exact Fin.ext (one fits a b)
  have := (once.subperm (l₂ := List.range 4) fun k hk => by
    obtain ⟨⟨n,v⟩,h,rfl⟩ := List.mem_map.mp hk
    exact List.mem_range.mpr (low n v h)).length_le
  simpa using this

theorem mapped : ∃ a b c d x y z, NameMap.insert none_ 1#u32 10 = ok (none,a) ∧ NameMap.insert a 3#u32 30 = ok (none,b) ∧ NameMap.insert b 3#u32 31 = ok (some 30,c) ∧
    NameMap.remove c 1#u32 = ok (some 10,d) ∧ NameMap.get d 3#u32 = ok x ∧ x = some 31 ∧ NameMap.contains_key d 1#u32 = ok y ∧ y = false ∧ NameMap.contains_key d 3#u32 = ok z ∧ z = true := by
  have nothing : ∀ n v, ¬Has none_ n v := fun n v h => by simp [Has,none_] at h
  have lone {o : Option Nat} {p : Nat → Prop} (h : ∀ w, o = some w ↔ p w) (n : ∀ w, ¬p w) : o = none := by
    cases o with | none => rfl | some w => exact absurd ((h w).mp rfl) (n w)
  have room {m : NameMap Nat} (fits : Fits m) (low : ∀ n v, Has m n v → n.val < 4) {n : Std.U32} (h : n.val < 4) : Room m n := ⟨by omega,by have := few fits low; omega⟩
  obtain ⟨o1,a,r1,f1,w1,h1⟩ := insert_is fresh 1#u32 10 (room fresh (fun n v h => absurd h (nothing n v)) (by decide))
  have l1 : ∀ n v, Has a n v → n.val < 4 := fun n v h => by have := (h1 n v).mp h; split at this <;> [(subst n; decide);exact absurd this (nothing _ _)]
  obtain ⟨o2,b,r2,f2,w2,h2⟩ := insert_is f1 3#u32 30 (room f1 l1 (by decide))
  have l2 : ∀ n v, Has b n v → n.val < 4 := fun n v h => by have := (h2 n v).mp h; split at this <;> [(subst n; decide);exact l1 _ _ this]
  obtain ⟨o3,c,r3,f3,w3,h3⟩ := insert_is f2 3#u32 31 (room f2 l2 (by decide))
  have l3 : ∀ n v, Has c n v → n.val < 4 := fun n v h => by have := (h3 n v).mp h; split at this <;> [(subst n; decide);exact l2 _ _ this]
  obtain ⟨o4,d,r4,f4,w4,h4⟩ := remove_is f3 (by have := few f3 l3; omega) 1#u32
  obtain ⟨x,r5,w5⟩ := get_is f4 3#u32
  obtain ⟨y,r6,w6⟩ := contains_is f4 1#u32
  obtain ⟨z,r7,w7⟩ := contains_is f4 3#u32
  have e1 := lone w1 (nothing _)
  have e2 := lone w2 fun w h => by have := (h1 _ _).mp h; rw [ite_eq_right (by decide)] at this; exact nothing _ _ this
  have e3 := (w3 30).mpr ((h2 _ _).mpr (by simp))
  have e4 := (w4 10).mpr ((h3 _ _).mpr (by rw [ite_eq_right (by decide)]; exact (h2 _ _).mpr (by rw [ite_eq_right (by decide)]; exact (h1 _ _).mpr (by simp))))
  have last : Has d 3#u32 31 := (h4 _ _).mpr ⟨by decide,(h3 _ _).mpr (by simp)⟩
  subst e1 e2 e3 e4
  exact ⟨a,b,c,d,x,y,z,r1,r2,r3,r4,r5,(w5 31).mpr last,r6,by
    rw [Bool.eq_false_iff,ne_eq,w6]; rintro ⟨v,h⟩; exact ((h4 _ _).mp h).1 rfl,r7,w7.mpr ⟨_,last⟩⟩

#print axioms mapped
end MachoNameMapExample
