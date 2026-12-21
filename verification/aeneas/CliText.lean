import Aeneas

/-! Reduce the standard string patterns used by the CLI to predicates
on bytes. Separators are single ASCII bytes. No Unicode normalization
or decoding of the text on either side is needed. -/
open Aeneas Aeneas.Std Result core.str.pattern
namespace CliText

abbrev bytes (s : Str) : List Std.U8 := Slice.val s

theorem same {a b : Str} : a = b ↔ bytes a = bytes b := by
  exact ⟨fun e => congrArg bytes e, fun e => Slice.ext a b e⟩

theorem starts (s p : Str) :
    core.str.Str.starts_with PatternStr s p = ok ((bytes p).isPrefixOf (bytes s)) := by
  simp [core.str.Str.starts_with, width, bytes]
  split <;> apply Bool.eq_iff_iff.mpr <;> simp_all

theorem startsChar (s : Str) (c : Char) :
    core.str.Str.starts_with PatternChar s c = ok ((character c).isPrefixOf (bytes s)) := by
  simp [core.str.Str.starts_with, width, bytes]
  split <;> apply Bool.eq_iff_iff.mpr <;> simp_all

private theorem widthByte (b : Std.U8) (xs : List Std.U8) :
    width [[b]] xs = if xs.head? = some b then some 1 else none := by
  cases xs with
  | nil => simp [width]
  | cons a xs =>
    by_cases h : a = b
    · subst a; simp [width]
    · simp [width, h, Ne.symm h]

theorem stripByte (s : Str) (c : Char) (b : Std.U8) (byte : character c = [b]) :
    core.str.Str.strip_prefix PatternChar s c =
      ok (if (bytes s).head? = some b then some (Str.dropBytes s 1) else none) := by
  simp [core.str.Str.strip_prefix, byte, widthByte, bytes]

theorem trim (s : Str) (c : Char) (b : Std.U8) (byte : character c = [b]) :
    ∃ t, core.str.Str.trim_start_matches PatternChar s c = ok t ∧
      bytes t = (bytes s).dropWhile (· == b) := by
  have cut (xs : List Std.U8) : xs.drop (skip [[b]] xs) = xs.dropWhile (· == b) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      by_cases eq : a = b
      · subst a
        simp [skip, widthByte, List.dropWhile, ih]
      · simp [skip, widthByte, List.dropWhile, eq, show (a == b) = false by simp [eq]]
  simp only [core.str.Str.trim_start_matches, byte]
  refine ⟨_, rfl, ?_⟩
  simp [bytes, Str.dropBytes, cut]

/-- Delimiters include a leading or trailing separator. An absent
delimiter is distinct from one with an empty suffix. -/
def partition (b : Std.U8) (xs : List Std.U8) : Option (List Std.U8 × List Std.U8) :=
  if b ∈ xs then some (xs.takeWhile (· != b), (xs.dropWhile (· != b)).drop 1) else none

theorem split (s : Str) (c : Char) (b : Std.U8) (byte : character c = [b]) :
    ∃ v, core.str.Str.split_once PatternChar s c = ok v ∧
      v.map (fun (l,r) => (bytes l, bytes r)) = partition b (bytes s) := by
  have cut (xs : List Std.U8) :
      (locate [[b]] xs).map (fun (i,n) => (xs.take i, xs.drop (i+n))) = partition b xs := by
    induction xs with
    | nil => simp [locate, widthByte, partition]
    | cons a xs ih =>
      by_cases eq : a = b
      · subst a
        simp [locate, widthByte, partition, List.takeWhile, List.dropWhile]
      · rw [locate, widthByte, ite_eq_right_iff.mpr (by simp [eq])]
        cases found : locate [[b]] xs with
        | none =>
          simp [found, partition] at ih
          simp [partition, ih, Ne.symm eq]
        | some pair =>
          rcases pair with ⟨i,n⟩
          simp only [found, Option.map_some, partition] at ih
          split at ih
          · rename_i mem
            simp [partition, mem, show (a != b) = true by simp [eq], List.takeWhile, List.dropWhile, Nat.succ_add,
              (Prod.mk.inj (Option.some.inj ih)).1, (Prod.mk.inj (Option.some.inj ih)).2]
          · contradiction
  simp only [core.str.Str.split_once, byte]
  refine ⟨_, rfl, ?_⟩
  rw [Option.map_map]
  simpa [Function.comp_def, bytes, Str.takeBytes, Str.dropBytes] using cut (bytes s)

theorem containsByte (w : Str) (c : Char) (b : Std.U8) (byte : character c = [b]) :
    core.str.Str.contains PatternChar w c = ok (decide (b ∈ bytes w)) := by
  obtain ⟨v, found, spec⟩ := CliText.split w c b byte
  have map := congrArg (fun p => Option.isSome p) spec
  simp only [core.str.Str.split_once, Result.ok.injEq] at found
  subst v
  simp only [Option.isSome_map] at map
  unfold core.str.Str.contains
  rw [map]
  unfold partition
  split <;> simp_all

theorem hasEquals (w : Str) :
    core.str.Str.contains PatternChar w '=' = ok (decide (61#u8 ∈ bytes w)) :=
  containsByte w '=' 61#u8 (by decide +kernel)

end CliText
