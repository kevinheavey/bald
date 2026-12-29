import PeSectionOrder
import StubBytes
import Straight

/-! The order of section names, as in `.CRT$XCA`. Bald compares the first eight bytes as one number and the whole names only if they agree.
See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_pe_section_order
namespace PeNameOrder

/-- By their bytes, a name before the longer ones that begin with it. -/
def text (a b : List Std.U8) : Ordering := (List.zip a b).foldr (fun p rest => (compare p.1.val p.2.val).then rest) (compare a.length b.length)

/-- The first `n` bytes, with zeros behind a shorter name. -/
def pad : Nat → List Std.U8 → List Std.U8
  | 0, _ => []
  | n+1, [] => 0#u8 :: pad n []
  | n+1, x::xs => x :: pad n xs

/-- Lists of one length. -/
def even (a b : List Std.U8) : Ordering := (List.zip a b).foldr (fun p rest => (compare p.1.val p.2.val).then rest) .eq

/-- The number that begins with the first byte. -/
def big : List Std.U8 → Nat
  | [] => 0
  | b::rest => b.val*256^rest.length+big rest

theorem pad_length (n : Nat) : ∀ a, (pad n a).length = n := by
  induction n with
  | zero => intro a; rfl
  | succ n ih => intro a; cases a <;> simp [pad,ih]

theorem pad_eq (n : Nat) : ∀ a : List Std.U8, pad n a = a.take n ++ List.replicate (n-a.length) 0#u8 := by
  induction n with
  | zero => intro a; simp [pad]
  | succ n ih => intro a; cases a <;> simp [pad,ih,List.replicate_succ]

theorem big_lt (l : List Std.U8) : big l < 256^l.length := by
  induction l with
  | nil => simp [big]
  | cons b rest ih =>
    have : b.val < 256 := by have := b.hBounds; scalar_tac
    simp only [big,List.length_cons,Nat.pow_succ]
    calc b.val*256^rest.length+big rest < b.val*256^rest.length+256^rest.length := by omega
      _ = (b.val+1)*256^rest.length := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ 256*256^rest.length := Nat.mul_le_mul_right _ (by omega)
      _ = 256^rest.length*256 := Nat.mul_comm _ _

private theorem big_append (l : List Std.U8) (b : Std.U8) : big (l++[b]) = 256*big l+b.val := by
  induction l with
  | nil => simp [big]
  | cons x xs ih => simp only [List.cons_append,big,ih,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.pow_succ]; ring

theorem big_reverse (l : List Std.U8) : Stub.unsigned l.reverse = big l := by
  induction h : l.length generalizing l with
  | zero => rw [List.eq_nil_of_length_eq_zero h]; rfl
  | succ n ih =>
    obtain ⟨xs,x,rfl⟩ : ∃ xs x, l = xs ++ [x] := ⟨l.dropLast,l.getLast (by rintro rfl; simp at h),(List.dropLast_append_getLast _).symm⟩
    rw [List.reverse_append,big_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,Stub.unsigned]
    rw [ih xs (by simpa using h)]
    omega

/-- **Numbers compare as the lists do.** -/
theorem compare_big : ∀ a b : List Std.U8, a.length = b.length → compare (big a) (big b) = even a b
  | [], [], _ => rfl
  | x::xs, y::ys, h => by
    have len : xs.length = ys.length := by simpa using h
    have ih := compare_big xs ys len
    have lx := big_lt xs
    have ly := big_lt ys
    rw [← len] at ly
    simp only [big,even,List.zip_cons_cons,List.foldr_cons,← len]
    change _ = (compare x.val y.val).then (even xs ys)
    rcases Nat.lt_trichotomy x.val y.val with c | c | c
    · rw [Nat.compare_eq_lt.mpr c]
      refine Nat.compare_eq_lt.mpr ?_
      have := Nat.mul_le_mul_right (256^xs.length) (show x.val+1 ≤ y.val from c)
      rw [Nat.add_mul,Nat.one_mul] at this
      omega
    · rw [c,Nat.compare_eq_eq.mpr rfl]
      change _ = even xs ys
      rw [← ih]
      rcases Nat.lt_trichotomy (big xs) (big ys) with d | d | d
      · rw [Nat.compare_eq_lt.mpr d]; exact Nat.compare_eq_lt.mpr (by omega)
      · rw [d]; exact (Nat.compare_eq_eq.mpr rfl).trans (Nat.compare_eq_eq.mpr rfl).symm
      · rw [Nat.compare_eq_gt.mpr d]; exact Nat.compare_eq_gt.mpr (by omega)
    · rw [Nat.compare_eq_gt.mpr c]
      refine Nat.compare_eq_gt.mpr ?_
      have := Nat.mul_le_mul_right (256^xs.length) (show y.val+1 ≤ x.val from c)
      rw [Nat.add_mul,Nat.one_mul] at this
      omega

theorem text_cons (x y : Std.U8) (xs ys : List Std.U8) : text (x::xs) (y::ys) = (compare x.val y.val).then (text xs ys) := by
  simp only [text,List.zip_cons_cons,List.foldr_cons,List.length_cons]
  congr 2
  rcases Nat.lt_trichotomy xs.length ys.length with c | c | c
  · rw [Nat.compare_eq_lt.mpr c,Nat.compare_eq_lt.mpr (by omega)]
  · rw [Nat.compare_eq_eq.mpr c,Nat.compare_eq_eq.mpr (by omega)]
  · rw [Nat.compare_eq_gt.mpr c,Nat.compare_eq_gt.mpr (by omega)]

private theorem even_same (l : List Std.U8) : even l l = .eq := by
  rw [← compare_big l l rfl]; exact Nat.compare_eq_eq.mpr rfl

/-- **The first bytes decide right, if they do.** -/
theorem first_bytes (n : Nat) : ∀ a b : List Std.U8, even (pad n a) (pad n b) = .eq ∨ even (pad n a) (pad n b) = text a b := by
  induction n with
  | zero => exact fun _ _ => .inl rfl
  | succ n ih =>
    intro a b
    have cons : ∀ (x y : Std.U8) (p q : List Std.U8), even (x::p) (y::q) = (compare x.val y.val).then (even p q) := fun _ _ _ _ => rfl
    cases a with
    | nil =>
      cases b with
      | nil => exact .inl (even_same _)
      | cons y ys =>
        have lt : text [] (y::ys) = .lt := Nat.compare_eq_lt.mpr (by simp)
        rw [lt]
        simp only [pad,cons]
        by_cases z : y.val = 0
        · rw [z]
          rcases ih [] ys with h | h
          · exact .inl h
          · cases ys with
            | nil => exact .inl (even_same _)
            | cons w ws => exact .inr (h.trans (Nat.compare_eq_lt.mpr (by simp)))
        · exact .inr (by rw [show compare (0#u8 : Std.U8).val y.val = .lt from Nat.compare_eq_lt.mpr (by simp; omega)]; rfl)
    | cons x xs =>
      cases b with
      | nil =>
        have gt : text (x::xs) [] = .gt := Nat.compare_eq_gt.mpr (by simp)
        rw [gt]
        simp only [pad,cons]
        by_cases z : x.val = 0
        · rw [z]
          rcases ih xs [] with h | h
          · exact .inl h
          · cases xs with
            | nil => exact .inl (even_same _)
            | cons w ws => exact .inr (h.trans (Nat.compare_eq_gt.mpr (by simp)))
        · exact .inr (by rw [show compare x.val (0#u8 : Std.U8).val = .gt from Nat.compare_eq_gt.mpr (by simp; omega)]; rfl)
      | cons y ys =>
        simp only [pad,cons,text_cons]
        cases compare x.val y.val with
        | eq => exact ih xs ys
        | lt | gt => exact .inr rfl

private theorem word (a : Std.Array Std.U8 8#usize) : (core.num.U64.from_be_bytes a).val = big a.val := by
  have e : (core.num.U64.from_be_bytes a).val = (BitVec.fromBEBytes (a.val.map Std.U8.bv)).toNat := by
    change ((BitVec.fromBEBytes (a.val.map Std.U8.bv)).cast (by simp) : BitVec 64).toNat = _
    simp
  rw [e,← big_reverse,← Stub.little,List.map_reverse,BitVec.fromBEBytes]
  simp

/-- The key of a name is its first eight bytes. -/
theorem key_ok (a : Slice Std.U8) : ∃ k, name_key a = ok k ∧ k.val = big (pad 8 a.val) := by
  refine Straight.result (p := fun k : Std.U64 => k.val = big (pad 8 a.val)) ?_
  unfold name_key
  step*
  rw [word]
  congr 1
  rw [pad_eq]
  have copied : ∀ x : List Std.U8, x.length ≤ 8 → (List.replicate 8 0#u8).setSlice! 0 x = x ++ List.replicate (8-x.length) 0#u8 := by
    intro x h
    simp only [List.setSlice!,List.length_replicate,Nat.sub_zero,Nat.min_eq_left h,List.take_zero,List.nil_append,Nat.zero_add,List.drop_replicate,List.take_length]
  have cut : a.val.take (min a.val.length 8) = a.val.take 8 := by
    rcases Nat.le_total a.val.length 8 with h | h
    · rw [Nat.min_eq_left h,List.take_length,List.take_of_length_le h]
    · rw [Nat.min_eq_right h]
  have := copied (a.val.take 8) (by simp)
  have left_ : 8-min a.val.length 8 = 8-a.val.length := by omega
  simp_all [List.replicate]

/-- `.CRT$`, which begins the names of the lists that the C runtime walks. -/
def runtime : List Std.U8 := [46#u8,67#u8,82#u8,84#u8,36#u8]

/-- What sorts sections of one key: the names that are longer than their keys. Those of the C runtime's lists have another first byte in GNU's keys. -/
def whole (key : Std.U64) (longer : List Std.U8) : List Std.U8 :=
  if 8 < longer.length ∧ (big (pad 8 longer) = key.val ∨ longer.take 5 = runtime ∧ big (pad 8 longer) % 2^56 = key.val % 2^56) then longer else []

private theorem apart (x k : Std.U64) : (x ^^^ k) = 0#u64 ↔ x.val = k.val := by
  rw [UScalar.eq_equiv,UScalar.val_xor,show (0#u64 : Std.U64).val = 0 from rfl]
  exact Nat.xor_eq_zero_iff

private theorem prefixed (longer : Slice Std.U8) :
    core.slice.Slice.starts_with core.cmp.PartialEqU8 longer (Array.to_slice (Array.make 5#usize [46#u8,67#u8,82#u8,84#u8,36#u8])) = ok (decide (longer.val.take 5 = runtime)) := by
  rw [core.slice.Slice.starts_with_u8]
  congr 1
  have : (Array.to_slice (Array.make 5#usize [46#u8,67#u8,82#u8,84#u8,36#u8])).val = runtime := by simp [Array.to_slice,Array.make,runtime]
  rw [this,Bool.eq_iff_iff,List.isPrefixOf_iff_prefix,decide_eq_true_iff,List.prefix_map_iff_of_injective fun a b h => UScalar.eq_of_val_eq h,List.prefix_iff_eq_take]
  exact eq_comm

set_option linter.unusedSimpArgs false in
theorem beyond_ok (key : Std.U64) (longer : Slice Std.U8) : ∃ r, beyond key longer = ok r ∧ r.val = whole key longer.val := by
  obtain ⟨n,named,nv⟩ := key_ok longer
  have low : ∀ z : Std.U64, z.val = ((n ^^^ key).val <<< 8) % 2^64 → (z = 0#u64 ↔ n.val % 2^56 = key.val % 2^56) := by
    intro z hz
    rw [UScalar.eq_equiv,hz,UScalar.val_xor,show (0#u64 : Std.U64).val = 0 from rfl,Nat.shiftLeft_eq,
      show 2^64 = 2^56*2^8 from rfl,Nat.mul_mod_mul_right,Nat.xor_mod_two_pow]
    constructor
    · intro h; exact Nat.xor_eq_zero_iff.mp (by omega)
    · intro h; rw [Nat.xor_eq_zero_iff.mpr h]
  have shift : ∃ z : Std.U64, (n ^^^ key) <<< 8#i32 = ok z ∧ Std.U64.wrapping_shl (n ^^^ key) (IScalar.hcast .U32 8#i32) = z ∧ z.val = ((n ^^^ key).val <<< 8) % 2^64 := by
    obtain ⟨z,run,h,bits⟩ := Straight.result (U64.ShiftLeft_IScalar_spec (n ^^^ key) 8#i32 (by simp) (by simp))
    refine ⟨z,run,?_,by rw [h,show U64.size = 2^64 by simp [U64.size,U64.numBits]]; rfl⟩
    rw [Straight.shlU64 _ _ (by simp),← bits]
  obtain ⟨z,run,run',zv⟩ := shift
  have is := low z zv
  have eq := apart n key
  unfold beyond whole
  rw [named]
  have size : longer.len > 8#usize ↔ 8 < longer.val.length := by simp [Slice.len]
  simp only [bind_ok,lift,prefixed,run,run',← nv,eq,is,size,decide_eq_true_eq]
  split_ifs <;> first | exact ⟨_,rfl,rfl⟩ | (exfalso; tauto)

#print axioms beyond_ok
end PeNameOrder
