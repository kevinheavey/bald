import CliWordsRefines
import CliText
import CliReservedRefines

/-! The same one-dash exceptions are used here as for emulation scanning.
The split decision is based on the first '='. The suffix, including an
empty suffix or another '=', is one complete value. -/
open Aeneas Aeneas.Std Result bald_args_spelling
open core.iter.traits.iterator core.str.pattern CliText
open CliChoice.Extracted

namespace CliSpelling

attribute [local implicit_reducible] Str
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

def separateNames : List Str :=
  [toStr "architecture", toStr "assert", toStr "chroot", toStr "discard-section",
   toStr "dynamic-linker", toStr "filler", toStr "fini", toStr "gpsize", toStr "init",
   toStr "library", toStr "library-path", toStr "Map", toStr "mri-script",
   toStr "no-discard-section", toStr "output", toStr "physical-image-base", toStr "plugin",
   toStr "section-align", toStr "section-order", toStr "split-stack-adjust-size",
   toStr "task-link", toStr "version-exports-section"]

def treatments : List Str :=
  [toStr "error", toStr "dynamic_lookup", toStr "warning", toStr "suppress"]

theorem treatment (v : Str) :
    ArgumentCursor.split.treatment v = ok (decide (v ∈ treatments)) := by
  rw [← lookup]
  simp only [ArgumentCursor.split.treatment, core.str.traits.PartialEqStr.eq, bind_ok,
    decide_eq_true_eq, treatments, listed, distribute]

theorem separated (s : Str) :
    splits_joined_value.separated_value s = ok (decide (s ∈ separateNames)) := by
  rw [← lookup]
  simp only [splits_joined_value.separated_value, core.str.traits.PartialEqStr.eq, bind_ok,
    decide_eq_true_eq, separateNames, listed, distribute]

theorem single (s : Str) : short_with_one_dash s = ok (short s) := by
  have strict : short_with_one_dash.exactly_two_dashes s = ok (decide (s ∈ strictNames)) := by
    rw [← lookup]
    simp only [short_with_one_dash.exactly_two_dashes, core.str.traits.PartialEqStr.eq, bind_ok,
      decide_eq_true_eq, strictNames, listed, distribute]
  match h : Slice.val s with
  | [] => simp [short_with_one_dash, short, core.str.Str.as_bytes, strict, h]
  | x :: xs =>
    simp [short_with_one_dash, short, core.str.Str.as_bytes, strict,
      Slice.index_usize, UScalar.le_equiv, h]
    split
    · simp; exact Or.inl rfl
    · rename_i miss
      have bad : x ≠ 108#u8 := miss
      simp [bad]

def takes (s : Str) (one : Bool) : Bool :=
  decide (s ∈ separateNames) && !(one && short s)

theorem arity (s : Str) (one : Bool) : splits_joined_value s one = ok (takes s one) := by
  cases one <;> by_cases mem : s ∈ separateNames <;>
    simp [splits_joined_value, takes, separated, single, mem]

def undash (s : Str) : Option Str :=
  if (bytes s).head? = some 45#u8 then some (Str.dropBytes s 1) else none

theorem strip (s : Str) : core.str.Str.strip_prefix PatternChar s '-' = ok (undash s) := by
  have dash : character '-' = [45#u8] := by decide +kernel
  have width' (xs : List Std.U8) :
      width [[45#u8]] xs = if xs.head? = some 45#u8 then some 1 else none := by
    cases xs with
    | nil => simp [width]
    | cons a xs =>
      by_cases h : a = 45#u8
      · subst a; simp [width]
      · simp [width, h, Ne.symm h]
  simp [core.str.Str.strip_prefix, dash, width', undash, bytes]

def accepts (head : Str) (lld : Bool) : Bool :=
  match undash head with
  | none => false
  | some rest =>
    match undash rest with
    | none => takes rest (!lld)
    | some k => takes k false

theorem eligible (s : Str) (lld : Bool) :
    ArgumentCursor.split.separate s lld = ok (accepts s lld) := by
  simp only [ArgumentCursor.split.separate, strip, bind_ok, accepts, arity]
  cases undash s with
  | none => rfl
  | some t =>
    simp only
    cases undash t <;> cases lld <;> rfl

def parts (w : Str) : Option (Str × Str) :=
  let xs := bytes w
  let i := (xs.takeWhile (· != 61#u8)).length
  if 61#u8 ∈ xs then some (Str.takeBytes w i, Str.dropBytes w (i+1)) else none

theorem parts_eq (s : Str) : core.str.Str.split_once PatternChar s '=' = ok (parts s) := by
  have eq : character '=' = [61#u8] := by decide +kernel
  obtain ⟨p, h, spec⟩ := CliText.split s '=' 61#u8 eq
  rw [h]
  unfold parts
  unfold partition at spec
  dsimp only
  split
  · rename_i found
    simp only [found, ↓reduceIte] at spec
    cases p with
    | none => contradiction
    | some pair =>
      rcases pair with ⟨l, r⟩
      have h := Prod.mk.inj (Option.some.inj spec)
      have joined : (bytes s).takeWhile (· != 61#u8) ++ (bytes s).dropWhile (· != 61#u8) = bytes s := List.takeWhile_append_dropWhile
      have left := congrArg (List.take ((bytes s).takeWhile (· != 61#u8)).length) joined
      have rest := congrArg (List.drop (((bytes s).takeWhile (· != 61#u8)).length+1)) joined
      rw [List.take_left] at left
      rw [List.drop_length_add_append] at rest
      congr 3
      · rw [same, h.1]
        simpa [Str.takeBytes, bytes] using left
      · rw [same, h.2]
        simpa [Str.dropBytes, bytes] using rest
  · rename_i absent
    simp [absent] at spec
    rw [spec]

end CliSpelling
