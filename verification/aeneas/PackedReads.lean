import LinkFields
import RelrElf
import RelrLoaded
import Batteries.Tactic.OpenPrivate

/-! The reader of the claim about whole links accepts a packed table that the encoder made, also with padding behind it or with nothing else. It wants no cursor past 2^64, so
the last address needs some distance from the end. -/
open LinkBytes (bytes)
open Relr
namespace PackedReads
open private windowSpec from RelrCodec

theorem expand_above (w : Nat) : ∀ n c bits, ∀ y ∈ expand w n c bits, c ≤ y
  | 0, _, _, _, h => by simp [expand] at h
  | n+1, c, bits, y, h => by
    have tail := expand_above w n (c+w) (bits/2) y
    simp only [expand] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_add_right _ _) (tail h)
    · exact Nat.le_trans (Nat.le_add_right _ _) (tail h)

theorem padding (n c : Nat) (room : c+504*n < 2^64) : readable (some c) (List.replicate n 1) = true := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,readable]
    simp only [show ((1 % 2 == 0) = false) by decide,Bool.false_eq_true,ite_false,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨Nat.lt_of_le_of_lt (by omega) room,ih _ (Nat.lt_of_le_of_lt (by omega) room)⟩

theorem packed (k : Nat) (cur : Option Nat) (xs : List Nat) (all : xs.length ≤ k) (even : ∀ x ∈ xs, x % 2 = 0) (top pad : Nat) (below : ∀ x ∈ xs, x ≤ top)
    (here : ∀ c, cur = some c → c ≤ top+504) (room : top+504*(pad+1) < 2^64) (start : pad = 0 ∨ xs ≠ [] ∨ cur ≠ none) : readable cur (pack 8 k cur xs ++ List.replicate pad 1) = true := by
  have finish : xs = [] → readable cur (List.replicate pad 1) = true := by
    rintro rfl
    cases cur with
    | none => rcases start with rfl | no | no <;> first | rfl | exact absurd rfl no
    | some c => exact padding _ _ (by have := here c rfl; omega)
  induction k generalizing xs cur with
  | zero => exact finish (List.eq_nil_of_length_eq_zero (by omega))
  | succ k ih =>
    cases xs with
    | nil => cases cur <;> simpa only [pack,List.nil_append] using finish rfl
    | cons x xs =>
      have low := below x List.mem_cons_self
      have parity := even x List.mem_cons_self
      have direct : readable cur (x :: (pack 8 k (some (x+8)) xs ++ List.replicate pad 1)) = true := by
        simp only [readable,parity,beq_self_eq_true,ite_true,Bool.and_eq_true,decide_eq_true_eq]
        refine ⟨by omega,ih _ _ (by simpa using all) (fun y h => even y (List.mem_cons_of_mem _ h)) (fun y h => below y (List.mem_cons_of_mem _ h)) (fun c h => ?_) (.inr (.inr nofun)) ?_⟩
        · cases h; omega
        · rintro rfl; exact padding _ _ (by omega)
      cases cur with
      | none => exact direct
      | some c =>
        obtain ⟨shape,_,progress⟩ := windowSpec 8 (slots 8) c (x :: xs)
        by_cases z : (window 8 (slots 8) c (x :: xs)).1 = 0
        · simpa only [pack,ite_eq_left z,List.cons_append] using direct
        · have less := progress z
          have reached : c ≤ top := by
            cases e : expand 8 (slots 8) c (window 8 (slots 8) c (x :: xs)).1 with
            | nil => rw [e,List.nil_append] at shape; rw [shape] at less; exact absurd less (Nat.lt_irrefl _)
            | cons y ys =>
              have mem : y ∈ expand 8 (slots 8) c (window 8 (slots 8) c (x :: xs)).1 := by rw [e]; exact List.mem_cons_self
              exact Nat.le_trans (expand_above _ _ _ _ _ mem) (below y (by rw [← shape]; exact List.mem_append_left _ mem))
          have rest {y : Nat} (h : y ∈ (window 8 (slots 8) c (x :: xs)).2) : y ∈ x :: xs := by rw [← shape]; exact List.mem_append_right _ h
          have odd : ((2*(window 8 (slots 8) c (x :: xs)).1+1) % 2 == 0) = false := by rw [show (2*(window 8 (slots 8) c (x :: xs)).1+1) % 2 = 1 by omega]; rfl
          simp only [pack,ite_eq_right z,List.cons_append,readable,odd,Bool.false_eq_true,ite_false,Bool.and_eq_true,decide_eq_true_eq]
          refine ⟨Nat.lt_of_le_of_lt (by omega) room,ih _ _ (by simp only [List.length_cons] at less all ⊢; omega) (fun y h => even y (rest h)) (fun y h => below y (rest h)) (fun c' h => ?_) (.inr (.inr nofun)) ?_⟩
          · cases h; omega
          · intro _; exact padding _ _ (by omega)

/-- The words of a table in the file. -/
theorem words (l : List Aeneas.Std.U8) : ∀ (ws : List Nat) (p : Nat), p+8*ws.length ≤ l.length → (∀ k n, ws[k]? = some n → Stub.unsigned (Stub.field l (p+8*k) 8) = n) →
    readWords 8 false ws.length (Store.read (Elf.bytes (bytes l)) p (8*ws.length)) = ws
  | [], _, _, _ => rfl
  | w :: ws, p, room, are => by
    rw [List.length_cons] at room
    have split : Store.read (Elf.bytes (bytes l)) p (8*(ws.length+1)) = Store.read (Elf.bytes (bytes l)) p 8 ++ Store.read (Elf.bytes (bytes l)) (p+8) (8*ws.length) := by
      unfold Store.read
      rw [show 8*(ws.length+1) = 8+8*ws.length by omega,List.range_add,List.map_append,List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp,Nat.add_assoc]
    have eight : (Store.read (Elf.bytes (bytes l)) p 8).length = 8 := by simp [Store.read]
    have first : value (Store.read (Elf.bytes (bytes l)) p 8) = w := (LinkFields.number_unsigned l p 8 (by omega)).trans (are 0 w rfl)
    rw [List.length_cons,split,readWords,List.take_left' eight,List.drop_left' eight,
      words l ws (p+8) (by omega) fun k n at_ => by rw [show p+8+8*k = p+8*(k+1) by omega]; exact are (k+1) n (by simpa using at_)]
    simp only [order,Bool.false_eq_true,ite_false,first]

/-- **The reader gets back all addresses** of a table that the encoder made. -/
theorem table {l : List Aeneas.Std.U8} {xs : List Nat} {p a n : Nat} (sorted : xs.Pairwise (· < ·)) (even : ∀ x ∈ xs, x % 2 = 0) (fits : (encode 8 xs).length ≤ n) (room : p+8*n ≤ l.length)
    (are : ∀ k v, (encode 8 xs ++ List.replicate (n-(encode 8 xs).length) 1)[k]? = some v → Stub.unsigned (Stub.field l (p+8*k) 8) = v) (top : Nat) (below : ∀ x ∈ xs, x ≤ top)
    (far : top+504*(n+1) < 2^64) : readLoaded (Elf.payload (bytes l) (some ⟨a,p,8*n⟩)) = some xs := by
  have long : (encode 8 xs ++ List.replicate (n-(encode 8 xs).length) 1).length = n := by simp; omega
  have read := words l _ p (by rw [long]; exact room) are
  rw [long] at read
  have size : (Store.read (Elf.bytes (bytes l)) p (8*n)).length = 8*n := by simp [Store.read]
  by_cases start : xs = []
  · subst start
    have none_ : ∀ n, (List.replicate n 1).dropWhile (· == 1) = [] := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rwa [List.replicate_succ,List.dropWhile_cons_of_pos (by decide)]
    simp only [show encode 8 [] = [] from rfl,List.nil_append,List.length_nil,Nat.sub_zero] at read
    unfold readLoaded
    simp only [Elf.payload,size,show 8*n/8 = n by omega,show 8*n%8 = 0 by omega,read,none_,ite_true]
    rfl
  refine readLoaded_of ?_
  have ok : readable none (encode 8 xs ++ List.replicate (n-(encode 8 xs).length) 1) = true :=
    packed xs.length none xs (Nat.le_refl _) even top _ below nofun (Nat.lt_of_le_of_lt (by omega) far) (.inr (.inl start))
  rw [incrementalSpec]
  simp only [Elf.payload,size,readWire,show 8*n/8 = n by omega,show 8*n%8 = 0 by omega,read,ok,true_and,ite_true]
  rw [roundTrip 8 (.inr rfl) xs sorted even]

#print axioms table
end PackedReads
