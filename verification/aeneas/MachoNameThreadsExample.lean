import MachoNameThreads
import MachoNameWorld
import MachoListsExample

/-! Three threads number `_f` of one member, and `_g` and `_f` of the next. All names want the last of 4 slots. The threads take their turns from the last definition to the first. -/
open Aeneas Aeneas.Std Result bald_macho_archive_numbers
open MachoNameTable MachoNameInsert MachoNameNumbers MachoNameThreads MachoSmallLink
namespace MachoNameThreadsExample

def H (_ : String) : Nat := 3

def definitions_ : List (Nat × String) := [(0,"_f"),(1,"_g"),(1,"_f")]

abbrev N (e : String) : Names String := listed 4 (by decide) H (definitions_.map (·.2)) e

/-- The table after one, two and three threads. -/
def one_ : Slots := Function.update (fun _ => none) 3 (some 2)
def two : Slots := Function.update one_ 0 (some 1)
def three : Slots := Function.update two 3 (some 0)

theorem steps (e : String) : (Good (N e) one_ ∧ Grows (N e) (fun _ => none) one_) ∧ (Good (N e) two ∧ Grows (N e) one_ two) ∧ Good (N e) three ∧ Grows (N e) two three := by
  have h0 : Good (N e) fun _ => none := fun _ _ _ h => by cases h
  have s2 : (N e).spot 2 0 = 3 := by simp [Names.spot,H]
  have s1 : (N e).spot 1 0 = 3 ∧ (N e).spot 1 1 = 0 := by simp [Names.spot,H]
  have h1 : Good (N e) one_ ∧ Grows (N e) (fun _ => none) one_ := h0.claim (p := 2) (j := 0) (show 0 < 4 by decide) (fun _ lt => by omega) rfl
  have h2 := h1.1.claim (p := 1) (j := 1) (show 1 < 4 by decide) (fun i lt => ⟨2,by
    obtain rfl : i = 0 := by omega
    rw [s1.1]; exact ⟨rfl,show "_f" ≠ "_g" by decide⟩⟩) (by rw [s1.2]; rfl)
  rw [s1.2] at h2
  exact ⟨h1,h2,h2.1.set (s := 3) (p := 0) (q := 2) rfl rfl (by decide)⟩

/-- Where each definition's thread found its name. -/
def slot (p : Nat) : Nat := if p = 1 then 0 else 3

theorem apart : ∀ p < 3, (∀ q < 3, slot p = slot q ↔ (N "").name p = (N "").name q) ∧ ∃ r, three (slot p) = some r ∧ r ≤ p ∧ (N "").name r = (N "").name p ∧ ∀ q < r, (N "").name q ≠ (N "").name p := by
  obtain ⟨h1,h2,h3⟩ := steps ""
  refine threads_is (Other := Eq) (A := fun p => if p = 0 then two else if p = 1 then one_ else fun _ => none) (B := fun p => if p = 0 then three else if p = 1 then two else one_) ?_ ?_ h3.1
  · intro p lt
    match p with
    | 0 => exact ⟨h3.1,h3.2,⟨by decide,0,Nat.le_refl _,rfl,rfl⟩,two,rfl,.inr (.inr ⟨2,rfl,rfl,rfl⟩)⟩
    | 1 => exact ⟨h2.1,h2.2,⟨by decide,1,Nat.le_refl _,rfl,rfl⟩,one_,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩
    | 2 => exact ⟨h1.1,h1.2,⟨by decide,2,Nat.le_refl _,rfl,rfl⟩,_,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩
  · intro p lt
    match p with
    | 0 => exact .refl
    | 1 => exact h3.2
    | 2 => exact h2.2.trans h3.2

/-- What the threads leave: `_f` is 0 and `_g` is 1. -/
def left_ : table.Numbered String :=
  { slots := vec [1#u64,table.EMPTY,table.EMPTY,0#u64], names := vec ["_f","_g"], definers := vec [0#usize,1#usize], ids := vec [0#u32,1#u32,0#u32] }

theorem fits : Fits 4 (by decide) H definitions_ left_ := by
  have word (i : Std.Usize) (v : Std.U64) (lt : i.val < 2) (is : v.val = i.val) : table.entry 3#u64 i = ok v ∧ table.number v = ok i := by
    obtain ⟨w,run,eq⟩ := entry_is (h := 3#u64) (p := i) (by omega)
    have same : w = v := UScalar.eq_of_val_eq (eq.trans (by rw [is]; simp [MachoNameInsert.code]))
    subst same
    obtain ⟨j,num,ji⟩ := number_is (hash := fun _ => 3) (v := w) (p := i.val) ⟨by omega,by rw [is]; simp [MachoNameInsert.code]⟩
    rw [num,UScalar.eq_of_val_eq ji]
    exact ⟨run,rfl⟩
  have w0 := word 0#usize 0#u64 (by decide) (by decide)
  have w1 := word 1#usize 1#u64 (by decide) (by decide)
  refine passes_are (first := three) (slot := slot) (by decide) (fun e => (steps e).2.2.1) ?_ ⟨?_,?_,by simp [left_,vec_val],by simp [left_,vec_val,definitions_],?_⟩
  · intro p lt
    match p, lt with
    | 0, _ => exact ⟨by decide,0,rfl,rfl⟩
    | 1, _ => exact ⟨by decide,1,rfl,rfl⟩
    | 2, _ => exact ⟨by decide,0,rfl,rfl⟩
  · refine ⟨fun p => if p = 2 then 0 else p,fun p t h => ?_,by simp only [left_,vec_val]; rfl,by simp only [left_,vec_val]; rfl⟩
    match p with
    | 0 => cases h; left; decide
    | 1 => cases h; left; decide
    | 2 => cases h; left; decide
    | p+3 => simp [definitions_] at h
  · intro s lt
    match s, lt with
    | 0, _ => exact ⟨_,by simp only [left_,vec_val]; rfl,3#u64,1#usize,"_g",rfl,by simp [H],by simp only [left_,vec_val]; rfl,w1.1⟩
    | 1, _ => exact ⟨_,by simp only [left_,vec_val]; rfl,rfl⟩
    | 2, _ => exact ⟨_,by simp only [left_,vec_val]; rfl,rfl⟩
    | 3, _ => exact ⟨_,by simp only [left_,vec_val]; rfl,3#u64,0#usize,"_f",rfl,by simp [H],by simp only [left_,vec_val]; rfl,w0.1⟩
  · have cast_ : UScalar.cast .Usize 0#u32 = 0#usize ∧ UScalar.cast .Usize 1#u32 = 1#usize := ⟨UScalar.eq_of_val_eq (by simp),UScalar.eq_of_val_eq (by simp)⟩
    intro p i h
    simp only [left_,vec_val] at h
    match p with
    | 0 => cases h; exact ⟨_,by simp only [left_,vec_val]; rfl,by rw [cast_.1]; exact w0.2⟩
    | 1 => cases h; exact ⟨_,by simp only [left_,vec_val]; rfl,by rw [cast_.2]; exact w1.2⟩
    | 2 => cases h; exact ⟨_,by simp only [left_,vec_val]; rfl,by rw [cast_.1]; exact w0.2⟩
    | p+3 => simp at h

/-- The search for a name, which compares names. -/
def same : core.ops.function.Fn String Std.Usize Bool where
  FnMutInst := { FnOnceInst := { call_once := fun t i => ok (decide (left_.names.val[i.val]? = some t)) }, call_mut := fun t i => ok (decide (left_.names.val[i.val]? = some t),t) }
  call t i := ok (decide (left_.names.val[i.val]? = some t))

/-- **`_g` has the number 1, and nothing has `_x`.** -/
theorem searched : ∃ i j, table.find same (alloc.vec.Vec.deref left_.slots) 3#u64 "_g" = ok (some i) ∧ i.val = 1 ∧ table.find same (alloc.vec.Vec.deref left_.slots) 3#u64 "_x" = ok j ∧ j = none := by
  have at_ (t : String) : ∀ (i : Std.Usize) (u : String), left_.names.val[i.val]? = some u → same.call t i = ok (decide (u = t)) := fun i u h => by simp [same,h]
  obtain ⟨i,ri,hi⟩ := fits_find ⟨2,rfl⟩ (by scalar_tac) (by decide) fits (t := "_g") (h := 3#u64) (by simp [H]) (at_ _) (s := alloc.vec.Vec.deref left_.slots) rfl
  obtain ⟨j,rj,hj⟩ := fits_find ⟨2,rfl⟩ (by scalar_tac) (by decide) fits (t := "_x") (h := 3#u64) (by simp [H]) (at_ _) (s := alloc.vec.Vec.deref left_.slots) rfl
  rw [show left_.names.val = ["_f","_g"] from vec_val _ _] at hi hj
  obtain ⟨i,rfl,is⟩ := Option.map_eq_some_iff.mp (hi.trans (show _ = some 1 by decide))
  exact ⟨i,j,ri,is,rj,by cases j with | none => rfl | some j => exact absurd hj (by simp [List.idxOf?_cons])⟩

/-- **What `b.o` of `MachoSmallLink` defines** has the numbers that the Lean linker gives it. -/
theorem defines_ : ∃ x, table.number_all MachoListsExample.named MachoListsExample.members 4#usize 3#usize = ok x ∧
    (MachoLoadRun.setting start [main 0] [a 2 1,b 2 2]).w.defines 1 = ["_g","_h"].map fun t => x.names.val.idxOf t := by
  obtain ⟨x,run,fits,_⟩ := MachoListsExample.numbered
  have := MachoNameWorld.defines_are (f := id) (r := start) (e := [main 0]) (z := [a 2 1,b 2 2]) Function.injective_id (by simp only [MachoListsExample.members,slice_val]; rfl) fits (m := 1)
    (s := slice ["_g","_h"]) (by simp [MachoListsExample.members,slice_val])
  exact ⟨x,run,by rw [this,slice_val]⟩

#print axioms apart
#print axioms fits
#print axioms searched
#print axioms defines_
end MachoNameThreadsExample
