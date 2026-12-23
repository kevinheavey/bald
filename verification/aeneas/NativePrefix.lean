import NativeMarks

/-! The option spellings that a driver reads before a native path, in any letter case but `--output=`. -/
open Aeneas Aeneas.Std Result bald_native_argv
namespace NativePrefix
set_option linter.unusedSimpArgs false
open NativeMarks

variable {σ : Type} [Foreign σ]

abbrev lower (l : List Std.U8) : List Nat := l.map core.str.lowerAscii

/-- `--output=` -/
def output : List Std.U8 := [45#u8,45#u8,111#u8,117#u8,116#u8,112#u8,117#u8,116#u8,61#u8]

/-- `/out:`, `-out:`, `--rpath=`, `-rpath=`, `--rpath-link=`, `-rpath-link=`, `/defaultlib:` and `-defaultlib:` -/
def spellings : List (List Nat) :=
  [[47,111,117,116,58],[45,111,117,116,58],
   [45,45,114,112,97,116,104,61],[45,114,112,97,116,104,61],
   [45,45,114,112,97,116,104,45,108,105,110,107,61],[45,114,112,97,116,104,45,108,105,110,107,61],
   [47,100,101,102,97,117,108,116,108,105,98,58],[45,100,101,102,97,117,108,116,108,105,98,58]]

/-- The length of the option spelling at the start of a word. -/
def joined (l : List Std.U8) : Option Nat :=
  if output <+: l then some 9 else (spellings.find? fun w => w.isPrefixOf (lower l)).map (·.length)

private theorem begins_exact (x w : Slice Std.U8) : begins x w = ok ((lower w.val).isPrefixOf (lower x.val)) := by
  have cutoff : (Slice.len x ≥ Slice.len w) = (w.val.length ≤ x.val.length) := by
    change ((Slice.len w).val ≤ (Slice.len x).val) = _; simp
  have pre : (lower w.val).isPrefixOf (lower x.val) = decide (lower w.val = (lower x.val).take w.val.length) := by
    rw [Bool.eq_iff_iff,List.isPrefixOf_iff_prefix,decide_eq_true_eq,List.prefix_iff_eq_take,List.length_map]
  unfold begins
  simp only [cutoff,pre]
  by_cases h : w.val.length ≤ x.val.length
  · obtain ⟨s,cut,sv⟩ : ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) x { «end» := Slice.len w } = ok s ∧
        s.val = x.val.take w.val.length :=
      ⟨_,by simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,h]; rfl,by simp [List.slice]⟩
    simp only [h,ite_true,cut,bind_ok,core.slice.ascii.SliceU8.eq_ignore_ascii_case,sv,← List.map_take]
    congr 1
    exact decide_eq_decide.mpr eq_comm
  · simp only [h,ite_false]
    have : lower w.val ≠ (lower x.val).take w.val.length := fun e => h (by
      have := congrArg List.length e; simp at this; omega)
    simp [this]

private theorem begins_make (x : Slice Std.U8) (n : Std.Usize) (l h) :
    begins x (Array.to_slice (Array.make n l h)) = ok ((lower l).isPrefixOf (lower x.val)) := by
  rw [begins_exact]; simp

private theorem starts_make (x : Slice Std.U8) (n : Std.Usize) (l h) :
    core.slice.Slice.starts_with core.cmp.PartialEqU8 x (Array.to_slice (Array.make n l h)) = ok (decide (l <+: x.val)) := by
  rw [starts]; simp

private theorem size_make (n : Std.Usize) (l : List Std.U8) (h) : (Slice.len (Array.to_slice (Array.make n l h))).val = l.length := by
  simp

private theorem low1 : lower [47#u8,111#u8,117#u8,116#u8,58#u8] = [47,111,117,116,58] := by decide +kernel
private theorem low2 : lower [45#u8,111#u8,117#u8,116#u8,58#u8] = [45,111,117,116,58] := by decide +kernel
private theorem low3 : lower [45#u8,45#u8,114#u8,112#u8,97#u8,116#u8,104#u8,61#u8] = [45,45,114,112,97,116,104,61] := by decide +kernel
private theorem low4 : lower [45#u8,114#u8,112#u8,97#u8,116#u8,104#u8,61#u8] = [45,114,112,97,116,104,61] := by decide +kernel
private theorem low5 : lower [45#u8,45#u8,114#u8,112#u8,97#u8,116#u8,104#u8,45#u8,108#u8,105#u8,110#u8,107#u8,61#u8] = [45,45,114,112,97,116,104,45,108,105,110,107,61] := by decide +kernel
private theorem low6 : lower [45#u8,114#u8,112#u8,97#u8,116#u8,104#u8,45#u8,108#u8,105#u8,110#u8,107#u8,61#u8] = [45,114,112,97,116,104,45,108,105,110,107,61] := by decide +kernel
private theorem low7 : lower [47#u8,100#u8,101#u8,102#u8,97#u8,117#u8,108#u8,116#u8,108#u8,105#u8,98#u8,58#u8] = [47,100,101,102,97,117,108,116,108,105,98,58] := by decide +kernel
private theorem low8 : lower [45#u8,100#u8,101#u8,102#u8,97#u8,117#u8,108#u8,116#u8,108#u8,105#u8,98#u8,58#u8] = [45,100,101,102,97,117,108,116,108,105,98,58] := by decide +kernel

private theorem path_exact (x : Slice Std.U8) : ∃ o, joined_path x = ok o ∧
    o.map (·.1.val) = ((spellings.drop 2).find? fun w => w.isPrefixOf (lower x.val)).map (·.length) := by
  unfold joined_path
  simp only [joined_path.closure.Insts.CoreOpsFunctionFnPairShared2SliceU8PathOptionOptionPairUsizePathOption.call,
    joined_path.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionPairUsizePathOption.call_once,
    joined_path.closure_2.Insts.CoreOpsFunctionFnOnceTupleOptionPairUsizePathOption.call_once,
    joined_path.closure_3.Insts.CoreOpsFunctionFnOnceTupleOptionPairUsizePathOption.call_once,
    joined_path.closure_4.Insts.CoreOpsFunctionFnOnceTupleOptionPairUsizePathOption.call_once,
    joined_path.closure_5.Insts.CoreOpsFunctionFnOnceTupleOptionPairUsizePathOption.call_once,
    core.option.Option.or_else,lift,bind_ok,begins_make,uncurry,low3,low4,low5,low6,low7,low8,spellings,List.drop,List.find?]
  generalize List.isPrefixOf (α := Nat) _ _ = b3
  generalize List.isPrefixOf (α := Nat) _ _ = b4
  generalize List.isPrefixOf (α := Nat) _ _ = b5
  generalize List.isPrefixOf (α := Nat) _ _ = b6
  generalize List.isPrefixOf (α := Nat) _ _ = b7
  generalize List.isPrefixOf (α := Nat) _ _ = b8
  cases b3
  · cases b4
    · cases b5
      · cases b6
        · cases b7
          · cases b8 <;> simp
          · simp
        · simp
      · simp
    · simp
  · simp

/-- An option spelling, in letters that a driver accepts. -/
structure Spelled (p : List Std.U8) (w : List Nat) : Prop where
  letters : lower p = w
  listed : p = output ∨ w ∈ spellings

theorem known (l : List Std.U8) (n : Nat) (h : joined l = some n) : n ≤ l.length ∧ ∃ w, w.length = n ∧ Spelled (l.take n) w := by
  unfold joined at h
  split at h
  · next start =>
    obtain rfl : 9 = n := Option.some.inj h
    have cut : l.take 9 = output := (List.prefix_iff_eq_take.mp start).symm
    exact ⟨start.length_le,_,by rw [cut]; rfl,rfl,.inl cut⟩
  · obtain ⟨w,found,rfl⟩ := Option.map_eq_some_iff.mp h
    have start := List.isPrefixOf_iff_prefix.mp (List.find?_some (p := fun w : List Nat => w.isPrefixOf (lower l)) found)
    have le := start.length_le
    refine ⟨by simpa using le,w,rfl,?_,.inr (List.mem_of_find?_eq_some found)⟩
    rw [lower,List.map_take]
    exact (List.prefix_iff_eq_take.mp start).symm

private theorem folded (l x : List Std.U8) (h : l <+: x) : lower l <+: lower x := List.IsPrefix.map _ h

private theorem spread (p x : List Std.U8) : lower (p ++ x) = lower p ++ lower x := List.map_append

/-- Whatever follows a spelling, a driver reads that spelling. -/
theorem kept (p x : List Std.U8) (w : List Nat) (h : Spelled p w) : joined (p ++ x) = some w.length := by
  obtain ⟨letters,rfl | listed⟩ := h
  · subst letters
    unfold joined
    rw [ite_eq_left (List.prefix_append ..)]
    rfl
  · have low := spread p x
    rw [letters] at low
    have out : ¬ output <+: p ++ x := by
      intro h
      have := folded _ _ h
      rw [low] at this
      have e : lower output = [45,45,111,117,116,112,117,116,61] := by decide +kernel
      rw [e] at this
      simp only [spellings,List.mem_cons,List.not_mem_nil,or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at this
    unfold joined
    rw [ite_eq_right out,low]
    simp only [spellings,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [spellings,List.find?,List.isPrefixOf]

theorem small (p : List Std.U8) (w : List Nat) (h : Spelled p w) : ∀ b ∈ p, b.val < 128 := by
  have all : ∀ n ∈ w, n < 128 := by
    rcases h.listed with e | listed
    · rw [← h.letters,e]; decide +kernel
    · exact (by decide +kernel : ∀ w ∈ spellings, ∀ n ∈ w, n < 128) w listed
  intro b inside
  have := all (core.str.lowerAscii b) (h.letters ▸ List.mem_map_of_mem inside)
  unfold core.str.lowerAscii at this
  split at this <;> omega

/-- A spelling starts with a dash or a slash, and never like the words that carry native bytes. -/
theorem start (p : List Std.U8) (w : List Nat) (h : Spelled p w) (x : List Std.U8) :
    (p.head? = some 45#u8 ∨ p.head? = some 47#u8) ∧ ¬ [45#u8,45#u8,98#u8] <+: p ++ x := by
  have case_ (c d : Std.U8) (e : core.str.lowerAscii c = d.val) (big : d.val < 65) : c = d := by
    apply UScalar.eq_of_val_eq
    unfold core.str.lowerAscii at e
    split at e <;> omega
  have head : w.head? = some 45 ∨ w.head? = some 47 := by
    rcases h.listed with e | listed
    · rw [← h.letters,e]; decide +kernel
    · exact (by decide +kernel : ∀ w ∈ spellings, w.head? = some 45 ∨ w.head? = some 47) w listed
  have third : ¬ [45,45,98] <+: w ∧ 3 ≤ w.length := by
    rcases h.listed with e | listed
    · rw [← h.letters,e]; decide +kernel
    · exact (by decide +kernel : ∀ w ∈ spellings, ¬ [45,45,98] <+: w ∧ 3 ≤ w.length) w listed
  constructor
  · cases p with
    | nil => rw [← h.letters] at head; simp at head
    | cons c p =>
      rw [← h.letters] at head
      simp only [lower,List.map_cons,List.head?_cons,Option.some.injEq] at head ⊢
      exact head.imp (fun e => case_ c 45#u8 e (by decide)) (fun e => case_ c 47#u8 e (by decide))
  · intro same
    have := folded _ _ same
    rw [spread,h.letters] at this
    have e : lower [45#u8,45#u8,98#u8] = [45,45,98] := by decide +kernel
    rw [e] at this
    exact third.1 (List.prefix_of_prefix_length_le this (List.prefix_append ..) third.2)

theorem prefix_exact (x : Slice Std.U8) : ∃ o, joined_prefix x = ok o ∧ o.map (·.val) = joined x.val := by
  by_cases h : x.val.head? = some 45#u8 ∨ x.val.head? = some 47#u8
  · have enter : joined_prefix x = (do
        let o1 ← output_prefix x
        core.option.Option.or_else joined_prefix.closure.Insts.CoreOpsFunctionFnOnceTupleOptionUsize o1 x) := by
      unfold joined_prefix
      rcases h with h | h <;> simp only [core.slice.Slice.first,h,bind_ok] <;> exact Straight.pass (x := true) rfl _
    obtain ⟨p,path,pv⟩ := path_exact x
    have other : core.option.Option.or_else joined_prefix.closure.Insts.CoreOpsFunctionFnOnceTupleOptionUsize none x = ok (p.map (·.1)) := by
      simp only [core.option.Option.or_else,joined_prefix.closure.Insts.CoreOpsFunctionFnOnceTupleOptionUsize.call_once,path,bind_ok]
      cases p <;> simp [core.option.Option.map,uncurry,
        joined_prefix.closure.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizePathOptionUsize.call_once]
    have found (n : Std.Usize) : core.option.Option.or_else joined_prefix.closure.Insts.CoreOpsFunctionFnOnceTupleOptionUsize (some n) x = ok (some n) := rfl
    rw [enter]
    unfold output_prefix joined output
    simp only [starts_make,begins_make,lift,bind_ok,low1,low2,decide_eq_true_eq]
    by_cases b0 : [45#u8,45#u8,111#u8,117#u8,116#u8,112#u8,117#u8,116#u8,61#u8] <+: x.val
    · simp only [b0,ite_true,bind_ok,found]
      exact ⟨_,rfl,rfl⟩
    · simp only [b0,ite_false,spellings,List.find?]
      simp only [spellings,List.drop,List.find?] at pv
      by_cases b1 : List.isPrefixOf [47,111,117,116,58] (lower x.val) = true
      · simp only [b1,ite_true,bind_ok,found]
        exact ⟨_,rfl,rfl⟩
      · by_cases b2 : List.isPrefixOf [45,111,117,116,58] (lower x.val) = true
        · simp only [Bool.not_eq_true] at b1
          simp only [b1,b2,ite_true,bind_ok,found,Bool.false_eq_true,ite_false]
          exact ⟨_,rfl,rfl⟩
        · simp only [Bool.not_eq_true] at b1 b2
          simp only [b1,b2,bind_ok,other,Bool.false_eq_true,ite_false]
          refine ⟨_,rfl,?_⟩
          rw [← pv]
          cases p <;> rfl
  · have none_ : joined x.val = none := by
      cases e : joined x.val with
      | none => rfl
      | some n =>
        obtain ⟨_,w,wide,spelled⟩ := known _ _ e
        refine absurd ?_ h
        have := (start _ _ spelled []).1
        cases n with
        | zero => simp at this
        | succ n => rwa [List.head?_take,ite_eq_right (by omega)] at this
    refine ⟨none,?_,none_ ▸ rfl⟩
    unfold joined_prefix
    simp only [core.slice.Slice.first,bind_ok]
    cases e : x.val.head? with
    | none => exact Straight.pass (x := false) rfl _
    | some c =>
      rw [e] at h
      simp only [Option.some.injEq,not_or] at h
      refine (Straight.pass (x := false) ?_ _).trans rfl
      split
      · next is => cases is
      · next is =>
        cases is
        split
        · next is_ => exact absurd rfl h.1
        · next is_ => exact absurd rfl h.2
        · rfl

end NativePrefix

open NativePrefix
#print axioms prefix_exact
#print axioms kept
