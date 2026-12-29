import CliScan

/-! A joined -m word can be a long option, an abbreviation or a target.
Only the name up to the first '=' participates in long option lookup.
The extracted tables come from the spelling crate's build script. -/
open Aeneas Aeneas.Std Result bald_driver_options
namespace CliChoice.Extracted
attribute [local implicit_reducible] Str
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def singleNames : List Str :=
  [toStr "ma", toStr "maccatalyst_version_min", toStr "macos_version_min",
   toStr "macosx_version_min", toStr "major-image-version", toStr "major-os-version",
   toStr "major-subsystem-version", toStr "map", toStr "map-", toStr "map-w",
   toStr "map-wh", toStr "map-who", toStr "map-whol", toStr "map-whole", toStr "map-whole-",
   toStr "map-whole-f", toStr "map-whole-fi", toStr "map-whole-fil", toStr "map-whole-file",
   toStr "map-whole-files", toStr "mark_dead_strippable_dylib", toStr "max", toStr "max-",
   toStr "max-c", toStr "max-ca", toStr "max-cac", toStr "max-cach", toStr "max-cache",
   toStr "max-cache-", toStr "max-cache-s", toStr "max-cache-si", toStr "max-cache-siz",
   toStr "max-cache-size", toStr "max_default_common_align", toStr "max_relative_cache_size_lto",
   toStr "mcpu", toStr "minor-image-version", toStr "minor-os-version", toStr "minor-subsystem-version",
   toStr "mips-got-size", toStr "mllvm", toStr "multiply_defined", toStr "multiply_defined_unused"]

def longNames : List Str :=
  [toStr "map-whole-files", toStr "max-cache-size", toStr "merge-exidx-entries",
   toStr "mips-got-size", toStr "mllvm", toStr "mmap-output-file", toStr "mri-script",
   toStr "msvc-c2", toStr "msvc-c2-bc26", toStr "msvc-ltcg"]

def strictNames : List Str :=
  [toStr "architecture", toStr "export-dynamic-symbol", toStr "export-dynamic-symbol-list",
   toStr "format", toStr "mri-script", toStr "no-omagic", toStr "oformat", toStr "omagic",
   toStr "output", toStr "undefined-version"]

def listed (w : Str) : List Str → Bool
  | [] => false
  | x :: xs => if w = x then true else listed w xs

theorem lookup (w : Str) (xs : List Str) : listed w xs = decide (w ∈ xs) := by
  induction xs with
  | nil => simp [listed]
  | cons x xs ih =>
    by_cases h : w = x <;> simp [listed, h, ih]

theorem distribute {p : Prop} [Decidable p] (a b : Bool) :
    ok (if p then a else b) = (if p then ok a else ok b) := by
  split <;> rfl

theorem single_option (w : Str) : bald_args_spelling.m_single_or_prefix w = ok (decide (w ∈ singleNames)) := by
  rw [← lookup]
  simp only [bald_args_spelling.m_single_or_prefix, core.str.traits.PartialEqStr.eq, bind_ok,
    decide_eq_true_eq, singleNames, listed, distribute]

theorem long_option (w : Str) : bald_args_spelling.m_long w = ok (decide (w ∈ longNames)) := by
  rw [← lookup]
  simp only [bald_args_spelling.m_long, core.str.traits.PartialEqStr.eq, bind_ok,
    decide_eq_true_eq, longNames, listed, distribute]

def short (w : Str) : Bool :=
  decide ((Slice.val w).head? = some 108#u8 ∨ w ∈ strictNames)

theorem one_dash (w : Str) : bald_args_spelling.short_with_one_dash w = ok (short w) := by
  have strict : bald_args_spelling.short_with_one_dash.exactly_two_dashes w =
      ok (decide (w ∈ strictNames)) := by
    rw [← lookup]
    simp only [bald_args_spelling.short_with_one_dash.exactly_two_dashes,
      core.str.traits.PartialEqStr.eq, bind_ok, decide_eq_true_eq, strictNames, listed, distribute]
  match h : Slice.val w with
  | [] => simp [bald_args_spelling.short_with_one_dash, short, core.str.Str.as_bytes, strict, h]
  | x :: xs =>
    simp [bald_args_spelling.short_with_one_dash, short, core.str.Str.as_bytes, strict,
      Slice.index_usize, UScalar.le_equiv, h]
    split
    · simp; exact Or.inl rfl
    · rename_i miss
      have bad : x ≠ 108#u8 := miss
      simp [bad]

private def eqByte (b : Std.U8) := decide (b = 61#u8)

def before (w : Str) : Str :=
  Slice.from ((Slice.val w).take ((Slice.val w).findIdx eqByte))
    (by rw [List.length_take]; exact (Nat.min_le_right _ _).trans (Slice.length_ineq w))

theorem first_equals (w : Str) : bald_args_spelling.scan.before_equals w = ok (before w) := by
  let pred := bald_args_spelling.scan.before_equals.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool
  have exactPos := core.slice.iter.IteratorSliceIter.position_eq pred () eqByte (fun _ => rfl) w
  simp only [bald_args_spelling.scan.before_equals, core.str.Str.as_bytes, bind_ok, core.slice.Slice.iter]
  rw [exactPos]
  split
  · rename_i lt
    have hit := ((List.findIdx_eq (p := eqByte) lt).mp rfl).1
    have byte : (Slice.val w)[(Slice.val w).findIdx eqByte] = 61#u8 := of_decide_eq_true hit
    have cut : Str.boundary w ((Slice.val w).findIdx eqByte) := by
      simp [Str.boundary, List.getElem?_eq_getElem lt, byte]
    simp [core.str.Str.split_at, cut, before]
  · rename_i absent
    simp [before, List.take_of_length_le (Nat.le_of_not_lt absent)]

def reserved (arg : Str) : Bool :=
  let w := before (Slice.drop arg 1#usize)
  decide (w ∈ singleNames) || decide (w ∈ longNames) && !short w

theorem exclusions (arg : Str) (cut : Str.boundary arg 1) :
    bald_args_spelling.scan.reserved_m_option arg = ok (reserved arg) := by
  simp only [bald_args_spelling.scan.reserved_m_option, core.str.Str.split_at, show (1#usize).val = 1 by rfl,
    cut, ↓reduceIte, bind_ok, first_equals, single_option, long_option, one_dash, reserved]
  by_cases a : before (Slice.drop arg 1#usize) ∈ singleNames <;>
    by_cases b : before (Slice.drop arg 1#usize) ∈ longNames <;> simp [a, b]

end CliChoice.Extracted
