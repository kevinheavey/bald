import RustText

/-! The bytes of a text, character by character. A byte below 128 is a character of its own. -/
open Aeneas Aeneas.Std Result
namespace RustText

/-- The bytes of these characters. -/
def enc (cs : List Char) : List Std.U8 := bytes (String.ofList cs)

theorem enc_append (a b : List Char) : enc (a ++ b) = enc a ++ enc b := by
  rw [enc,enc,enc,← bytes_append]; congr 1; exact String.toList_inj.mp (by simp)

theorem enc_nil : enc [] = [] := by decide +kernel

theorem enc_cons (c : Char) (cs : List Char) : enc (c::cs) = enc [c] ++ enc cs := enc_append [c] cs

theorem enc_toList (w : String) : enc w.toList = bytes w := by rw [enc,String.ofList_toList]

theorem enc_char (c : Char) : (c.toNat < 128 ∧ ∃ b, enc [c] = [b] ∧ b.val = c.toNat) ∨ (128 ≤ c.toNat ∧ enc [c] ≠ [] ∧ ∀ b ∈ enc [c], 128 ≤ b.val) := by
  have v : enc [c] = (String.utf8EncodeChar c).map fun b => ⟨b.toBitVec⟩ := by
    have : String.ofList [c] = String.singleton c := String.toList_inj.mp (by simp)
    rw [enc,this]
    simp [bytes,String.toByteArray_singleton,List.utf8Encode_singleton]
  have num (n : Nat) (b : n < 256) : (⟨(UInt8.ofNat n).toBitVec⟩ : Std.U8).val = n := by
    simp only [UScalar.val]
    simp; omega
  have top : c.val.toNat < 1114112 := by
    have := c.valid
    simp only [UInt32.isValidChar,Nat.isValidChar] at this
    omega
  have nat : c.toNat = c.val.toNat := rfl
  rw [v,nat]
  unfold String.utf8EncodeChar
  simp only
  by_cases h : c.val.toNat ≤ 127
  · left
    rw [ite_eq_left h]
    exact ⟨by omega,_,rfl,num _ (by omega)⟩
  right
  refine ⟨by omega,?_,?_⟩
  · split
    · simp
    · split
      · simp
      · split <;> simp
  · intro b m
    rw [ite_eq_right h] at m
    split at m
    · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl <;> rw [num _ (by omega)] <;> omega
    split at m
    · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl <;> rw [num _ (by omega)] <;> omega
    · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl | rfl <;> rw [num _ (by omega)] <;> omega

/-- A test of characters that a test of bytes stands for. `high` is the answer for characters of more than one byte. -/
structure Tests (p : Char → Bool) (q : Std.U8 → Bool) (high : Bool) : Prop where
  low : ∀ c b, c.toNat < 128 → b.val = c.toNat → q b = p c
  char : ∀ c, 128 ≤ c.toNat → p c = high
  byte : ∀ b, 128 ≤ b.val → q b = high

theorem while_enc {p q} (t : Tests p q true) : ∀ cs, (enc cs).takeWhile q = enc (cs.takeWhile p)
  | [] => by rw [List.takeWhile_nil,enc_nil]; rfl
  | c::cs => by
    rw [enc_cons]
    rcases enc_char c with ⟨l,b,e,v⟩ | ⟨h,n,all⟩
    · rw [e,List.singleton_append,List.takeWhile_cons,List.takeWhile_cons,t.low c b l v]
      split
      · rw [enc_cons c,e,while_enc t cs]; rfl
      · exact enc_nil.symm
    · rw [List.takeWhile_append_of_pos (fun b m => t.byte b (all b m)),List.takeWhile_cons,t.char c h]
      simp only [↓reduceIte]
      rw [while_enc t cs,enc_cons c (cs.takeWhile p)]

theorem skip_enc {p q} (t : Tests p q false) : ∀ cs, (enc cs).dropWhile q = enc (cs.dropWhile p)
  | [] => by rw [List.dropWhile_nil,enc_nil]; rfl
  | c::cs => by
    rw [enc_cons]
    rcases enc_char c with ⟨l,b,e,v⟩ | ⟨h,n,all⟩
    · rw [e,List.singleton_append,List.dropWhile_cons,List.dropWhile_cons,t.low c b l v]
      split
      · exact skip_enc t cs
      · rw [enc_cons c,e]; rfl
    · rw [List.dropWhile_cons,t.char c h]
      simp only [Bool.false_eq_true,↓reduceIte]
      cases e : enc [c] with
      | nil => exact absurd e n
      | cons b bs =>
        rw [List.cons_append,List.dropWhile_cons,t.byte b (all b (by rw [e]; simp)),enc_cons c,e]
        simp

theorem while_enc_low {p q} (t : Tests p q false) : ∀ cs, (enc cs).takeWhile q = enc (cs.takeWhile p)
  | [] => by rw [List.takeWhile_nil,enc_nil]; rfl
  | c::cs => by
    rw [enc_cons]
    rcases enc_char c with ⟨l,b,e,v⟩ | ⟨h,n,all⟩
    · rw [e,List.singleton_append,List.takeWhile_cons,List.takeWhile_cons,t.low c b l v]
      split
      · rw [enc_cons c,e,while_enc_low t cs]; rfl
      · exact enc_nil.symm
    · rw [List.takeWhile_cons,t.char c h]
      simp only [Bool.false_eq_true,↓reduceIte,enc_nil]
      cases e : enc [c] with
      | nil => exact absurd e n
      | cons b bs => rw [List.cons_append,List.takeWhile_cons,t.byte b (all b (by rw [e]; simp))]; rfl

/-- The same from the end. -/
theorem trim_enc {p q} (t : Tests p q false) (cs : List Char) : ((enc cs).reverse.dropWhile q).reverse = enc (cs.reverse.dropWhile p).reverse := by
  suffices ∀ rs : List Char, ((enc rs.reverse).reverse.dropWhile q).reverse = enc (rs.dropWhile p).reverse by
    have := this cs.reverse; rwa [List.reverse_reverse] at this
  intro rs
  induction rs with
  | nil => simp [enc_nil]
  | cons c rs step =>
    rw [List.reverse_cons,enc_append,List.reverse_append]
    rcases enc_char c with ⟨l,b,e,v⟩ | ⟨h,n,all⟩
    · rw [e,List.reverse_singleton,List.singleton_append,List.dropWhile_cons,List.dropWhile_cons,t.low c b l v]
      split
      · exact step
      · rw [List.reverse_cons,List.reverse_reverse,List.reverse_cons,enc_append,e]
    · rw [List.dropWhile_cons,t.char c h]
      simp only [Bool.false_eq_true,↓reduceIte]
      have : (enc [c]).reverse ≠ [] := by simpa using n
      cases e : (enc [c]).reverse with
      | nil => exact absurd e this
      | cons b bs =>
        have m : b ∈ enc [c] := by rw [← List.mem_reverse,e]; simp
        rw [List.cons_append,List.dropWhile_cons,t.byte b (all b m)]
        simp only [Bool.false_eq_true,↓reduceIte]
        rw [← List.cons_append,← e,← List.reverse_append,List.reverse_reverse,List.reverse_cons,enc_append]

theorem enc_empty {cs : List Char} : enc cs = [] ↔ cs = [] := by
  constructor
  · intro h
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [enc_cons] at h
      have h := (List.append_eq_nil_iff.mp h).1
      rcases enc_char c with ⟨_,b,e,_⟩ | ⟨_,n,_⟩
      · rw [e] at h; cases h
      · exact absurd h n
  · rintro rfl; exact enc_nil

theorem any_enc {p q} (t : Tests p q false) : ∀ cs, (enc cs).any q = cs.any p
  | [] => by rw [enc_nil]; rfl
  | c::cs => by
    rw [enc_cons,List.any_append,List.any_cons,any_enc t cs]
    congr 1
    rcases enc_char c with ⟨l,b,e,v⟩ | ⟨h,n,all⟩
    · rw [e]; simp [t.low c b l v]
    · rw [t.char c h]; exact List.any_eq_false.mpr fun b m => by rw [t.byte b (all b m)]; simp

/-- An ASCII text at the end of the bytes is at the end of the characters. -/
theorem suffix_enc : ∀ {s cs : List Char}, (∀ c ∈ s, c.toNat < 128) → (enc s <:+ enc cs ↔ s <:+ cs) := by
  intro s cs small_
  constructor
  · revert cs
    induction s using List.reverseRecOn with
    | nil => intro cs _; exact List.nil_suffix
    | append_singleton s k step =>
      intro cs h
      have low : k.toNat < 128 := small_ k (by simp)
      rcases enc_char k with ⟨_,b,eb,vb⟩ | ⟨h',_⟩
      swap; omega
      rw [enc_append,eb] at h
      obtain ⟨pre,h⟩ := h
      cases cs using List.reverseRecOn with
      | nil => rw [enc_nil] at h; simp at h
      | append_singleton cs c =>
        rw [enc_append,← List.append_assoc] at h
        rcases enc_char c with ⟨_,b',eb',vb'⟩ | ⟨_,n,all⟩
        · rw [eb'] at h
          have h := List.append_inj' h rfl
          have same : c = k := by
            have : b = b' := by simpa using h.2
            exact Char.ext (UInt32.toNat_inj.mp (by show c.toNat = k.toNat; rw [← vb',← vb,this]))
          subst same
          obtain ⟨q,hq⟩ := step (fun x m => small_ x (List.mem_append_left _ m)) ⟨pre,h.1⟩
          exact ⟨q,by rw [← hq,List.append_assoc]⟩
        · have last := congrArg List.getLast? h
          rw [List.getLast?_append,List.getLast?_append] at last
          cases e : enc [c] using List.reverseRecOn with
          | nil => exact absurd e n
          | append_singleton xs x =>
            rw [e] at last
            have : b = x := by simpa using last
            have := all x (by rw [e]; simp)
            subst b; omega
  · rintro ⟨q,rfl⟩; exact ⟨enc q,(enc_append _ _).symm⟩
end RustText
