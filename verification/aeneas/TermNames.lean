import ArgsDiagnostics

/-! Which terminal names get colored diagnostics on Unix, for names of any length and any bytes. -/
open Aeneas Aeneas.Std Result bald_args_diagnostics
namespace TermNames

/-- The bytes of an ASCII literal. -/
def ascii (s : String) : List Std.U8 := s.toList.map fun c => ⟨BitVec.ofNat 8 c.toNat⟩

/-- LLVM's rule: six whole names, four families by their first letters, and any name ending in `color`. -/
def Colored (term : List Std.U8) : Prop :=
  term ∈ ["alacritty","ansi","cygwin","ghostty","kitty","linux"].map ascii ∨
    (∃ p ∈ ["screen","xterm","vt100","rxvt"].map ascii, p <+: term) ∨ ascii "color" <:+ term

theorem eq_u8 (x y : Slice Std.U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x y = ok (decide (x.val = y.val)) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  congr 1
  apply Bool.eq_iff_iff.mpr
  have inj : Function.Injective (UScalar.val (ty := .U8)) := fun a b h => UScalar.eq_of_val_eq h
  simp [(List.map_injective_iff.mpr inj).eq_iff]

theorem starts (x y : Slice Std.U8) :
    core.slice.Slice.starts_with core.cmp.PartialEqU8 x y = ok (decide (y.val <+: x.val)) := by
  unfold core.slice.Slice.starts_with
  split
  · rw [eq_u8]
    simp [List.prefix_iff_eq_take,Slice.length]
  · rename_i h
    congr 1
    exact (decide_eq_false fun p => h p.length_le).symm

theorem ends (x y : Slice Std.U8) :
    core.slice.Slice.ends_with core.cmp.PartialEqU8 x y = ok (decide (y.val <:+ x.val)) := by
  unfold core.slice.Slice.ends_with
  split
  · rw [eq_u8]
    simp [List.suffix_iff_eq_drop,Slice.length]
  · rename_i h
    congr 1
    exact (decide_eq_false fun p => h p.length_le).symm

/-- The bytes of a literal array. -/
theorem literal (n : Std.Usize) (l : List Std.U8) (h : l.length = n.val) :
    (Array.to_slice (Array.make n l h)).val = l := by simp

/-- Comparing a name with a literal of its length. -/
theorem same (x y : Slice Std.U8) (n : Std.Usize) (hx : Slice.len x = n) (hy : y.val.length = n.val) :
    core.intrinsics.slice_prefix_mismatch x y n = ok (if x.val = y.val then 0#i32 else 1#i32) := by
  have hx : x.val.length = n.val := by rw [← hx]; simp
  unfold core.intrinsics.slice_prefix_mismatch
  have h : n.val ≤ x.length ∧ n.val ≤ y.length := ⟨hx.ge,hy.ge⟩
  rw [ite_eq_left h,List.take_of_length_le hx.le,List.take_of_length_le hy.le]

theorem words : ascii "alacritty" = [97#u8,108#u8,97#u8,99#u8,114#u8,105#u8,116#u8,116#u8,121#u8] ∧
    ascii "ansi" = [97#u8,110#u8,115#u8,105#u8] ∧
    ascii "cygwin" = [99#u8,121#u8,103#u8,119#u8,105#u8,110#u8] ∧
    ascii "ghostty" = [103#u8,104#u8,111#u8,115#u8,116#u8,116#u8,121#u8] ∧
    ascii "kitty" = [107#u8,105#u8,116#u8,116#u8,121#u8] ∧
    ascii "linux" = [108#u8,105#u8,110#u8,117#u8,120#u8] ∧
    ascii "screen" = [115#u8,99#u8,114#u8,101#u8,101#u8,110#u8] ∧
    ascii "xterm" = [120#u8,116#u8,101#u8,114#u8,109#u8] ∧
    ascii "vt100" = [118#u8,116#u8,49#u8,48#u8,48#u8] ∧
    ascii "rxvt" = [114#u8,120#u8,118#u8,116#u8] ∧
    ascii "color" = [99#u8,111#u8,108#u8,111#u8,114#u8] := by decide +kernel

theorem colors (term : Slice Std.U8) :
    ∃ b, terminal.ansi_name term = ok b ∧ (b = true ↔ Colored term.val) := by
  unfold terminal.ansi_name
  simp only [lift,bind_ok,starts,ends,literal]
  have rest (whole : Bool) (is : whole = true ↔ term.val ∈ ["alacritty","ansi","cygwin","ghostty","kitty","linux"].map ascii) :
      ∃ b, (if whole = true then ok true else
        if decide (ascii "screen" <+: term.val) = true then ok true else
        if decide (ascii "xterm" <+: term.val) = true then ok true else
        if decide (ascii "vt100" <+: term.val) = true then ok true else
        if decide (ascii "rxvt" <+: term.val) = true then ok true else
        ok (decide (ascii "color" <:+ term.val))) = ok b ∧ (b = true ↔ Colored term.val) := by
    refine ⟨whole || decide (ascii "screen" <+: term.val) || decide (ascii "xterm" <+: term.val) ||
      decide (ascii "vt100" <+: term.val) || decide (ascii "rxvt" <+: term.val) ||
      decide (ascii "color" <:+ term.val),?_,?_⟩
    · repeat' split
      all_goals simp_all
    · simp only [Colored,← is,Bool.or_eq_true,decide_eq_true_eq]
      simp [or_assoc]
  have size (n : Std.Usize) : Slice.len term = n ↔ term.val.length = n.val :=
    ⟨fun h => by rw [← h]; simp,fun h => UScalar.eq_of_val_eq (by rw [← h]; simp)⟩
  obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11⟩ := words
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
    w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11] at rest
  -- Each length admits one or two names, and other lengths none.
  by_cases h9 : Slice.len term = 9#usize
  on_goal 2 => by_cases h4 : Slice.len term = 4#usize
  on_goal 3 => by_cases h6 : Slice.len term = 6#usize
  on_goal 4 => by_cases h7 : Slice.len term = 7#usize
  on_goal 5 => by_cases h5 : Slice.len term = 5#usize
  case neg =>
    simp only [h9,h4,h6,h7,h5,↓reduceIte,bind_ok]
    refine rest false (iff_of_false (by decide) ?_)
    rw [size] at h9 h4 h6 h7 h5
    rintro (m | m | m | m | m | m) <;> rw [m] at h9 h4 h6 h7 h5 <;> simp at h9 h4 h6 h7 h5
  · rw [ite_eq_left h9]
    rw [same _ _ _ h9 (by simp),literal]
    by_cases e0 : term.val = [97#u8,108#u8,97#u8,99#u8,114#u8,105#u8,116#u8,116#u8,121#u8]
    · rw [ite_eq_left e0]
      simp only [bind_ok]
      split
      · simp only [bind_ok]
        exact rest true (iff_of_true rfl (by simp [e0]))
      · rename_i no; exact absurd rfl no
    rw [ite_eq_right e0]
    simp only [bind_ok]
    split
    · rename_i no; exact absurd no (by decide)
    simp only [bind_ok]
    refine rest false (iff_of_false (by decide) ?_)
    rw [size] at h9
    rintro (m | m | m | m | m | m) <;> first | exact e0 m | (rw [m] at h9; simp at h9)
  · rw [ite_eq_right h9,ite_eq_left h4]
    rw [same _ _ _ h4 (by simp),literal]
    by_cases e0 : term.val = [97#u8,110#u8,115#u8,105#u8]
    · rw [ite_eq_left e0]
      simp only [bind_ok]
      split
      · simp only [bind_ok]
        exact rest true (iff_of_true rfl (by simp [e0]))
      · rename_i no; exact absurd rfl no
    rw [ite_eq_right e0]
    simp only [bind_ok]
    split
    · rename_i no; exact absurd no (by decide)
    simp only [bind_ok]
    refine rest false (iff_of_false (by decide) ?_)
    rw [size] at h4
    rintro (m | m | m | m | m | m) <;> first | exact e0 m | (rw [m] at h4; simp at h4)
  · rw [ite_eq_right h9,ite_eq_right h4,ite_eq_left h6]
    rw [same _ _ _ h6 (by simp),literal]
    by_cases e0 : term.val = [99#u8,121#u8,103#u8,119#u8,105#u8,110#u8]
    · rw [ite_eq_left e0]
      simp only [bind_ok]
      split
      · simp only [bind_ok]
        exact rest true (iff_of_true rfl (by simp [e0]))
      · rename_i no; exact absurd rfl no
    rw [ite_eq_right e0]
    simp only [bind_ok]
    split
    · rename_i no; exact absurd no (by decide)
    simp only [bind_ok]
    refine rest false (iff_of_false (by decide) ?_)
    rw [size] at h6
    rintro (m | m | m | m | m | m) <;> first | exact e0 m | (rw [m] at h6; simp at h6)
  · rw [ite_eq_right h9,ite_eq_right h4,ite_eq_right h6,ite_eq_left h7]
    rw [same _ _ _ h7 (by simp),literal]
    by_cases e0 : term.val = [103#u8,104#u8,111#u8,115#u8,116#u8,116#u8,121#u8]
    · rw [ite_eq_left e0]
      simp only [bind_ok]
      split
      · simp only [bind_ok]
        exact rest true (iff_of_true rfl (by simp [e0]))
      · rename_i no; exact absurd rfl no
    rw [ite_eq_right e0]
    simp only [bind_ok]
    split
    · rename_i no; exact absurd no (by decide)
    simp only [bind_ok]
    refine rest false (iff_of_false (by decide) ?_)
    rw [size] at h7
    rintro (m | m | m | m | m | m) <;> first | exact e0 m | (rw [m] at h7; simp at h7)
  · rw [ite_eq_right h9,ite_eq_right h4,ite_eq_right h6,ite_eq_right h7,ite_eq_left h5]
    rw [same _ _ _ h5 (by simp),literal]
    by_cases e0 : term.val = [107#u8,105#u8,116#u8,116#u8,121#u8]
    · rw [ite_eq_left e0]
      simp only [bind_ok]
      split
      · simp only [bind_ok]
        exact rest true (iff_of_true rfl (by simp [e0]))
      · rename_i no; exact absurd rfl no
    rw [ite_eq_right e0]
    simp only [bind_ok]
    split
    · rename_i no; exact absurd no (by decide)
    rw [same _ _ _ h5 (by simp),literal]
    by_cases e1 : term.val = [108#u8,105#u8,110#u8,117#u8,120#u8]
    · rw [ite_eq_left e1]
      simp only [bind_ok]
      split
      · simp only [bind_ok]
        exact rest true (iff_of_true rfl (by simp [e1]))
      · rename_i no; exact absurd rfl no
    rw [ite_eq_right e1]
    simp only [bind_ok]
    split
    · rename_i no; exact absurd no (by decide)
    refine rest false (iff_of_false (by decide) ?_)
    rw [size] at h5
    rintro (m | m | m | m | m | m) <;> first | exact e0 m | exact e1 m | (rw [m] at h5; simp at h5)

#print axioms colors

end TermNames
