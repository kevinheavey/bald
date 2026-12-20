import RelrElf

/-! The concrete byte-array writer shared by static and dynamic ELF.
Its entire result, including untouched bytes, agrees with Store.queue. -/
namespace Relr.ByteStore
open Store Elf

def blit : ByteArray → Nat → List Nat → Option ByteArray
  | b, _, [] => some b
  | b, p, x :: xs =>
    if h : p < b.size then
      if x < 256 then blit (b.set p (.ofNat x) h) (p+1) xs else none
    else none

def batch : ByteArray → List Write → Option ByteArray
  | b, [] => some b
  | b, w :: ws => (blit b w.offset w.bytes).bind fun b' => batch b' ws

private theorem setSize (b : ByteArray) (i : Nat) (x : UInt8) (h : i < b.size) :
    (b.set i x h).size = b.size := by
  cases b
  exact Array.size_set ..

private theorem setAt (b : ByteArray) (p x : Nat) (h : p < b.size) (hx : x < 256) (i : Nat) :
    bytes (b.set p (.ofNat x) h) i = if p = i then x else bytes b i := by
  unfold bytes
  by_cases hi : i < b.size
  · rw [dite_eq_left (by rw [setSize]; exact hi),dite_eq_left hi]
    cases b with
    | mk a =>
      change ((a.set p (UInt8.ofNat x) h)[i]'(by rw [Array.size_set]; exact hi)).toNat = if p = i then x else (a[i]'hi).toNat
      rw [Array.getElem_set]
      split
      · exact UInt8.toNat_ofNat_of_lt hx
      · rfl
  · rw [dite_eq_right (by rw [setSize]; exact hi),dite_eq_right hi,ite_eq_right (by omega)]

private theorem blitExact (b : ByteArray) (p : Nat) (xs : List Nat) (c : ByteArray)
    (ok : blit b p xs = some c) :
    c.size = b.size ∧ bytes c = applyWrite (bytes b) ⟨p,xs⟩ := by
  induction xs generalizing b p with
  | nil =>
    rw [blit] at ok
    cases ok
    refine ⟨rfl,?_⟩
    funext i
    exact (unchanged _ _ _ (by dsimp; omega)).symm
  | cons x xs ih =>
    rw [blit] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i range width
    obtain ⟨size,eq⟩ := ih _ _ ok
    refine ⟨size.trans (setSize ..),?_⟩
    rw [eq]
    funext i
    simp only [applyWrite,setAt _ _ _ range width]
    by_cases lt : i < p
    · simp [show ¬ p ≤ i by omega,show ¬ p+1 ≤ i by omega,show p ≠ i by omega]
    by_cases atP : i = p
    · subst i; simp [show ¬ p+1 ≤ p by omega]
    rw [ite_eq_left (show p+1 ≤ i by omega),ite_eq_left (show p ≤ i by omega),ite_eq_right (show p ≠ i by omega),
      show i-p = (i-(p+1))+1 by omega]
    simp

theorem batchExact (b : ByteArray) (ws : List Write) (c : ByteArray)
    (ok : batch b ws = some c) : c.size = b.size ∧ bytes c = queue (bytes b) ws := by
  induction ws generalizing b with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons w ws ih =>
    rw [batch,Option.bind_eq_some_iff] at ok
    obtain ⟨d,first,tail⟩ := ok
    obtain ⟨sd,ed⟩ := blitExact _ _ _ _ first
    obtain ⟨sc,ec⟩ := ih _ tail
    refine ⟨sc.trans sd,?_⟩
    rw [ec,ed]
    rfl

private theorem blitTotal (b : ByteArray) (p : Nat) (xs : List Nat)
    (room : p + xs.length ≤ b.size) (width : ∀ x ∈ xs, x < 256) :
    ∃ c, blit b p xs = some c := by
  induction xs generalizing b p with
  | nil => exact ⟨b,rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at room
    have h : p < b.size := by omega
    rw [blit,dite_eq_left h,ite_eq_left (width x (by simp))]
    exact ih _ _ (by rw [setSize]; omega) (fun y hy => width y (by simp [hy]))

theorem batchTotal (b : ByteArray) (ws : List Write)
    (ready : ∀ w ∈ ws, w.offset + w.bytes.length ≤ b.size ∧ ∀ x ∈ w.bytes, x < 256) :
    ∃ c, batch b ws = some c := by
  induction ws generalizing b with
  | nil => exact ⟨b,rfl⟩
  | cons w ws ih =>
    obtain ⟨space,width⟩ := ready w (by simp)
    obtain ⟨d,first⟩ := blitTotal b w.offset w.bytes space width
    have sd := (blitExact _ _ _ _ first).1
    rw [batch,first,Option.bind_some]
    exact ih d (by rw [sd]; exact fun x hx => ready x (by simp [hx]))

end Relr.ByteStore
