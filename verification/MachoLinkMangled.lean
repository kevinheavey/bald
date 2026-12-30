import MachoLinkImage

/-! Rust's own names, as the bytes that a linker sees. `View.mangled` is about the names of a finished image. -/
namespace MachoLink
open CoreLink

/-- An older name of rustc ends in a hash of 16 digits, before what LLVM adds. -/
def hashed (cs : List UInt8) : Bool :=
  let path := View.ahead [46,108,108,118,109,46] cs
  let hash := path.drop (path.length-20)
  (hash.take 3 == [49,55,104]) && hash.length == 20 && ((hash.drop 3).take 16).all (fun c => 48 ≤ c && c ≤ 57 || 97 ≤ c && c ≤ 102) && hash.getLast? == some 69

/-- A byte of a name, as a character. -/
def char (c : UInt8) : Char := Char.ofNat c.toNat

set_option maxRecDepth 4000 in
theorem char_nat : ∀ n < 256, (Char.ofNat n).toNat = n := by decide

theorem char_inj {a b : UInt8} : char a = char b ↔ a = b := by
  refine ⟨fun h => ?_,congrArg _⟩
  have := congrArg Char.toNat h
  unfold char at this
  rw [char_nat _ a.toNat_lt,char_nat _ b.toNat_lt] at this
  exact UInt8.toNat_inj.mp this

theorem prefix_map : ∀ (sep cs : List UInt8), (sep.map char).isPrefixOf (cs.map char) = sep.isPrefixOf cs
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: sep, c :: cs => by
    have : (char a == char c) = (a == c) := by
      rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,char_inj]
    simp only [List.map_cons,List.isPrefixOf_cons_cons,prefix_map sep cs,this]

theorem ahead_map (sep : List UInt8) : ∀ cs : List UInt8, View.ahead (sep.map char) (cs.map char) = (View.ahead sep cs).map char
  | [] => rfl
  | c :: cs => by
    have := prefix_map sep (c :: cs)
    simp only [List.map_cons,View.ahead] at this ⊢
    rw [this]
    split <;> simp [ahead_map sep cs]

theorem letters_list (cs : List UInt8) : (Image.letters cs).toList = cs.map char := by
  simp [Image.letters,ofLetters,char,Function.comp_def]

set_option maxRecDepth 4000 in
theorem hex_char : ∀ c : UInt8, (48 ≤ c && c ≤ 57 || 97 ≤ c && c ≤ 102) = true → ((char c).isDigit || 'a' ≤ char c && char c ≤ 'f') = true := by
  decide

/-- **A program may leave out what Bald takes for one of Rust's names.** -/
theorem hashed_mangled {cs : List UInt8} (starts : [95,95,90,78] <+: cs) (h : hashed cs = true) : View.mangled (Image.letters cs) = true := by
  unfold hashed at h
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨seventeen,long⟩,hex⟩,last⟩ := h
  have sep : ".llvm.".toList = [46,108,108,118,109,46].map char := by decide
  unfold View.mangled
  simp only [letters_list,sep,ahead_map,List.length_map,← List.map_drop,← List.map_take,Bool.or_eq_true,Bool.and_eq_true]
  refine .inr ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · rw [show "__ZN".toList = [95,95,90,78].map char by decide,prefix_map]; simpa using starts
  · rw [seventeen]; decide
  · simpa using long
  · rw [List.all_map]
    exact List.all_eq_true.mpr fun c mem => hex_char c (List.all_eq_true.mp hex c mem)
  · rw [List.getLast?_map,last]; decide
/-- So with the names of its newer scheme, which start with `_R`. -/
theorem recent_mangled {cs : List UInt8} (starts : [95,95,82] <+: cs) : View.mangled (Image.letters cs) = true := by
  unfold View.mangled
  simp only [letters_list,Bool.or_eq_true]
  exact .inl (by rw [show "__R".toList = [95,95,82].map char by decide,prefix_map]; simpa using starts)

/-- What comes before the first place where `sep` starts. -/
theorem ahead_take {α : Type} [BEq α] [LawfulBEq α] {sep : List α} (some_ : sep ≠ []) : ∀ {l : List α} {n : Nat}, (∀ j < n, ¬sep <+: l.drop j) →
    (n = l.length ∨ sep <+: l.drop n) → View.ahead sep l = l.take n
  | [], n, _, _ => by simp [View.ahead]
  | c :: l, 0, _, stop => by
    rcases stop with stop | stop
    · simp at stop
    · have := List.isPrefixOf_iff_prefix.mpr (show sep <+: c :: l from stop)
      simp only [View.ahead,this,ite_true,List.take_zero]
  | c :: l, n+1, clear, stop => by
    have first : sep.isPrefixOf (c :: l) = false := by
      cases h : sep.isPrefixOf (c :: l) with
      | false => rfl
      | true => exact absurd (List.isPrefixOf_iff_prefix.mp h) (clear 0 (by omega))
    simp only [View.ahead,first,Bool.false_eq_true,ite_false,List.take_succ_cons]
    exact congrArg _ (ahead_take some_ (fun j lt => clear (j+1) (by omega)) (by simpa using stop))

end MachoLink
