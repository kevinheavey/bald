import NativeArgv
import IteratorStream

/-! What Bald makes of an option word that is not UTF-8, for a word of any length. -/
open Aeneas Aeneas.Std Result bald_native_argv
namespace NativeOptions
set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ] {F : Type}

/-- A nonempty directory joined to `-L`, which Mach-O spells in its own way. -/
def library (macho : Bool) : List Std.U8 → Option (List Std.U8)
  | a :: b :: dir => if !macho ∧ a = 45#u8 ∧ b = 76#u8 ∧ dir ≠ [] then some dir else none
  | _ => none

/-- Whether the first byte after the dashes is ASCII, as in every option name. -/
def named (word : List Std.U8) : Bool := (word.find? (· != 45#u8)).any fun b => decide (b.val < 128)

private theorem rest (inst : core.ops.function.FnOnce F Unit Bool) (word : Slice Std.U8) (f : F) :
    (do
      let i ← core.slice.Slice.iter word
      let (o,_) ← core.slice.iter.IteratorSliceIter.find
        (classify_option.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared1U8Bool inst) i ()
      let b ← core.option.Option.is_some_and (classify_option.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool inst) o ()
      if b then do
        let known ← inst.call_once f ()
        if known then ok NativeOption.UnsupportedValue else ok NativeOption.Unknown
      else ok NativeOption.Unknown) =
    if named word.val then (do let known ← inst.call_once f (); ok (if known then NativeOption.UnsupportedValue else .Unknown)) else ok .Unknown := by
  obtain ⟨j,found⟩ := IteratorStream.find (core.iter.traits.iterator.IteratorSliceIter Std.U8)
    (classify_option.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2Shared1U8Bool inst) () (· != 45#u8) (fun _ => rfl) (IteratorStream.slice word)
  have ascii (o : Option Std.U8) : core.option.Option.is_some_and
      (classify_option.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool inst) o () = ok (o.any fun b => decide (b.val < 128)) := by
    cases o with
    | none => rfl
    | some b =>
      simp [core.option.Option.is_some_and,classify_option.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool.call_once,
        core.num.U8.is_ascii]
  simp only [core.slice.Slice.iter,bind_ok]
  rw [show core.slice.iter.IteratorSliceIter.find _ _ _ = _ from found]
  simp only [bind_ok,uncurry,ascii]
  change (if named word.val = true then _ else _) = _
  split
  · congr 1; funext known; cases known <;> rfl
  · rfl

/-- The driver's option table is consulted only for a word with an option name that is no `-L` directory. The
directory is the rest of the word. -/
theorem classified (inst : core.ops.function.FnOnce F Unit Bool) (word : Slice Std.U8) (macho : Bool) (f : F) :
    match library macho word.val with
    | some dir => ∃ d, classify_option inst word macho f = ok (.LibraryDirectory d) ∧ d.val = dir
    | none => classify_option inst word macho f =
        if named word.val then (do let known ← inst.call_once f (); ok (if known then NativeOption.UnsupportedValue else .Unknown)) else ok .Unknown := by
  unfold classify_option
  cases macho with
  | true =>
    have : library true word.val = none := by unfold library; split <;> simp
    rw [this]
    simp only [ite_true]
    exact rest inst word f
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    rw [core.slice.Slice.strip_prefix_u8 (Array.Insts.CoreSliceSlicePattern Std.U8 2#usize) word _
      (Array.to_slice (Array.make 2#usize [45#u8,76#u8])) rfl]
    simp only [bind_ok]
    have two : (Array.to_slice (Array.make 2#usize [45#u8,76#u8])).length = 2 := rfl
    have view : (Array.to_slice (Array.make 2#usize [45#u8,76#u8])).val = [45#u8,76#u8] := rfl
    rw [two,view]
    have cut : (word.cutAt 2).2.val = word.val.drop 2 := by simp [Slice.cutAt]
    by_cases starts : word.val.take 2 = [45#u8,76#u8]
    · rw [ite_eq_left starts]
      obtain ⟨dir,shape⟩ : ∃ dir, word.val = 45#u8 :: 76#u8 :: dir := ⟨word.val.drop 2,by
        have := List.take_append_drop 2 word.val
        rw [starts] at this
        exact this.symm⟩
      rw [shape] at cut
      have keep : core.option.Option.filter (classify_option.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Shared1SliceU8Bool inst)
          (some (word.cutAt 2).2) () = ok (if dir = [] then none else some (word.cutAt 2).2) := by
        have empty : core.slice.Slice.is_empty (word.cutAt 2).2 = ok (decide (dir = [])) := by
          have : (word.cutAt 2).2.val = dir := cut
          cases dir <;> simp_all [core.slice.Slice.is_empty]
        simp only [core.option.Option.filter,classify_option.closure.Insts.CoreOpsFunctionFnOnceTupleShared2Shared1SliceU8Bool.call_once,empty,
          bind_ok]
        by_cases e : dir = [] <;> simp [e]
      rw [keep]
      by_cases e : dir = []
      · have : library false word.val = none := by rw [shape,e]; simp [library]
        rw [this]
        simp only [e,ite_true,bind_ok]
        exact rest inst word f
      · have : library false word.val = some dir := by rw [shape]; simp [library,e]
        rw [this]
        exact ⟨(word.cutAt 2).2,by simp only [e,ite_false,bind_ok],cut⟩
    · have : library false word.val = none := by
        unfold library
        split
        · rename_i a b dir shape
          rw [shape] at starts
          refine ite_eq_right fun h => starts ?_
          rw [h.2.1,h.2.2.1]
          rfl
        · rfl
      rw [ite_eq_right starts,this]
      simp only [core.option.Option.filter,bind_ok]
      exact rest inst word f

end NativeOptions

open NativeOptions
#print axioms classified
