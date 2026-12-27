import DriverParseFront
import Control_bald_args_pe_gnu

/-! Normal control and data of before_ambiguous. A segment follows the
extracted jumps up to a branch, return, or the loop header. The rules
below consume complete segments, including the test place and both
destinations. Registers _1, _7, _2 hold the input, enumerator and
takes_value. Absence of an applicable rule gives no successful run. -/
namespace DriverParseFront
open Aeneas Aeneas.Std Result bald_args_parser bald_args_pe_gnu
open Aeneas.Control Aeneas.Control.Data Control_bald_args_pe_gnu
open Relr.Dynamic.Extracted

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def segment : Nat → Nat → Option (List Write × Exit)
  | 0, _ => none
  | fuel + 1, pc => do
    let some b ← fn_ambig[pc]? | none
    let row ← data_fn_ambig.row? pc
    match b.exit with
    | .jump 4 => some (row,b.exit)
    | .jump next =>
      let (tail,exit) ← segment fuel next
      some (row ++ tail,exit)
    | _ => some (row,b.exit)

/-- Select the actual outgoing edge by the value of the tested register.
Reject any mismatch in the test, destination kind or ordered writes. -/
private def follow (pc : Nat) : List (Test × String) → Option (List Write × Exit)
  | [] => segment 5 pc
  | (test, label) :: more => do
    let (row, .switch actual arms none) ← segment 5 pc | none
    guard (test = actual)
    let next ← arms.lookup label
    let (tail, exit) ← follow next more
    some (row ++ tail,exit)

private def someItem : Test × String := (.variant "_8","core::option::Option::Some")
private def bit (reg : String) (value : Bool) : Test × String :=
  (.value reg,if value then "true" else "false")

private def init : List Write :=
  [⟨"_2", .use (.bool false)⟩,
   ⟨"_6", .other "&(*_1) with_metadata(read _1.metadata)"⟩,
   ⟨"_5", .call "core::slice::{[T]}::iter" [(.move "_6" .other)]⟩,
   ⟨"_4", .call "core::iter::traits::iterator::Iterator::enumerate" [(.move "_5" .other)]⟩,
   ⟨"_3", .call "core::iter::traits::collect::{impl core::iter::traits::collect::IntoIterator<Clause0_Item, I> for I}::into_iter" [(.move "_4" .other)]⟩,
   ⟨"_7", .use (.move "_3" .other)⟩]

private def fetch : List Write :=
  [⟨"_10", .other "&mut _7"⟩,
   ⟨"_9", .other "&two-phase-mut (*_10)"⟩,
   ⟨"_8", .call "core::iter::adapters::enumerate::{impl core::iter::traits::iterator::Iterator<(usize, Clause0_Item)> for core::iter::adapters::enumerate::Enumerate<I>}::next" [(.move "_9" .other)]⟩]

private def whole : List Write :=
  [⟨"_0", .use (.copy "_1" .other)⟩]

private def ignore : List Write :=
  [⟨"_11", .use (.copy "(_8 as variant core::option::Option::Some)._0.0" .usize)⟩,
   ⟨"_12", .use (.copy "(_8 as variant core::option::Option::Some)._0.1" .other)⟩,
   ⟨"_14", .other "&(*(*_12)) with_metadata(read (*_12).metadata)"⟩,
   ⟨"_13", .call "bald_args_pe_gnu::switch::ignore_in_relink" [(.move "_14" .other)]⟩,
   ⟨"_15", .use (.copy "_13" .bool)⟩]

private def prior : List Write :=
  [⟨"_16", .use (.copy "_2" .bool)⟩]

private def cutSlice : List Write :=
  [⟨"_19", .other "&(*_1) with_metadata(read _1.metadata)"⟩,
   ⟨"_21", .use (.copy "_11" .usize)⟩,
   ⟨"_20", .construct "core::ops::range::RangeTo<usize>" none [(.move "_21" .usize)]⟩,
   ⟨"_18", .call "core::slice::index::{impl core::ops::index::Index<I, Clause0_Output> for [T]}::index" [(.move "_19" .other), (.move "_20" .other)]⟩,
   ⟨"_17", .other "&(*_18) with_metadata(read _18.metadata)"⟩,
   ⟨"_0", .other "&(*_17) with_metadata(read _17.metadata)"⟩]

private def again : List Write :=
  [⟨"_23", .use (.copy "_13" .bool)⟩]

private def dash : List Write :=
  [⟨"_25", .other "&(*(*_12)) with_metadata(read (*_12).metadata)"⟩,
   ⟨"_24", .call "core::str::{str}::starts_with" [(.move "_25" .other), (.constant "const '-'")]⟩]

private def equals : List Write :=
  [⟨"_27", .other "&(*(*_12)) with_metadata(read (*_12).metadata)"⟩,
   ⟨"_26", .call "core::str::{str}::contains" [(.move "_27" .other), (.constant "const '='")]⟩,
   ⟨"_22", .not (.move "_26" .bool)⟩,
   ⟨"_2", .use (.move "_22" .bool)⟩]

private def plain : List Write :=
  [⟨"_22", .use (.bool false)⟩,
   ⟨"_2", .use (.move "_22" .bool)⟩]

private theorem finishPath : follow 4 [(.variant "_8","core::option::Option::None")] = some (fetch ++ whole,.ret) := by decide +kernel

private theorem optionPath : follow 4 [someItem,bit "move _15" false,bit "move _23" false,bit "move _24" true] =
      some (fetch ++ ignore ++ again ++ dash ++ equals,.jump 4) := by decide +kernel

private theorem operandPath : follow 4 [someItem,bit "move _15" false,bit "move _23" false,bit "move _24" false] =
      some (fetch ++ ignore ++ again ++ dash ++ plain,.jump 4) := by decide +kernel

private theorem cutPath : follow 4 [someItem,bit "move _15" true,bit "move _16" true] =
      some (fetch ++ ignore ++ prior ++ cutSlice,.ret) := by decide +kernel

/-- Successful normal paths used here. The Some arm binds _11 to i,
_12 to x and _13 to the translated ignore_in_relink result. -/
inductive Rounds (s : Slice Str) : Std.Usize → Bool → Slice Str → Prop where
  | finish {i prev}
    (next : advance (enumerate s i) = ok (none, enumerate s i))
    (path : follow 4 [(.variant "_8","core::option::Option::None")] = some (fetch ++ whole,.ret)) : Rounds s i prev s
  | option {i j x prev eq result}
    (next : advance (enumerate s i) = ok (some (i,x), enumerate s j))
    (ignored : switch.ignore_in_relink x = ok false)
    (flag : core.str.Str.starts_with core.str.pattern.PatternChar x '-' = ok true)
    (value : core.str.Str.contains core.str.pattern.PatternChar x '=' = ok eq)
    (path : follow 4 [someItem,bit "move _15" false,bit "move _23" false,bit "move _24" true] =
      some (fetch ++ ignore ++ again ++ dash ++ equals,.jump 4))
    (rest : Rounds s j (!eq) result) : Rounds s i prev result
  | operand {i j x prev result}
    (next : advance (enumerate s i) = ok (some (i,x), enumerate s j))
    (ignored : switch.ignore_in_relink x = ok false)
    (flag : core.str.Str.starts_with core.str.pattern.PatternChar x '-' = ok false)
    (path : follow 4 [someItem,bit "move _15" false,bit "move _23" false,bit "move _24" false] =
      some (fetch ++ ignore ++ again ++ dash ++ plain,.jump 4))
    (rest : Rounds s j false result) : Rounds s i prev result
  | cut {i j x result}
    (next : advance (enumerate s i) = ok (some (i,x), enumerate s j))
    (ignored : switch.ignore_in_relink x = ok true)
    (path : follow 4 [someItem,bit "move _15" true,bit "move _16" true] =
      some (fetch ++ ignore ++ prior ++ cutSlice,.ret))
    (slice : core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨i⟩ s = ok result) :
    Rounds s i true result

def BeforeAmbiguous (s out : Slice Str) : Prop :=
  follow 0 [] = some (init,.jump 4) ∧ (do
    let it ← core.slice.Slice.iter s
    let e ← core.iter.traits.iterator.Iterator.enumerate.trait_default
      (core.iter.traits.iterator.IteratorSliceIter Str) it
    core.iter.traits.collect.IntoIterator.Blanket.into_iter indexed e) = ok (enumerate s 0#usize) ∧
  Rounds s 0#usize false out

private theorem beginLoop (s out : Slice Str) (h : Rounds s 0#usize false out) :
    BeforeAmbiguous s out := by
  refine ⟨rfl,?_,h⟩
  simp [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter, enumerate]

theorem complete (s : Slice Str) (i : Std.Usize) (prev : Bool) (xs : List Str)
    (drop : s.val.drop i.val = xs)
    (clean : ∀ x ∈ xs, switch.ignore_in_relink x = ok false) : Rounds s i prev s := by
  induction xs generalizing i prev with
  | nil => exact .finish (stop s i drop) finishPath
  | cons x xs ih =>
    obtain ⟨j,_,_,next,tail,_⟩ := stepEnum s i x xs drop
    have rest := fun b => ih j b tail (fun y m => clean y (by simp [m]))
    have ignored := clean x (by simp)
    cases flag : (core.str.pattern.width (core.str.pattern.PatternChar.literals '-') x.val).isSome with
    | false => exact .operand next ignored (congrArg ok flag) operandPath (rest false)
    | true => exact .option next ignored (congrArg ok flag) rfl optionPath (rest _)

theorem ambiguous (strip : Bool) (s : Slice Str) (h : s.val = argv strip) :
    BeforeAmbiguous s s :=
  beginLoop s s (complete s _ _ _ h fun x m => (ordinary strip x m).2)

/-- The switch operands and next enumerator determine the return. -/
theorem unique {s out other : Slice Str} (a : BeforeAmbiguous s out)
    (b : BeforeAmbiguous s other) : out = other := by
  suffices ∀ i p x y, Rounds s i p x → Rounds s i p y → x = y from
    this _ _ _ _ a.2.2 b.2.2
  intro i p x y first
  induction first generalizing y <;> intro second <;> cases second <;>
    grind only [ok.injEq]

/-- Both detached options set _2. Replacing their operand by an
ignored switch reaches the RangeTo return, dropping that switch. -/
def probe (x : Str) : Slice Str :=
  Slice.from [x,toStr "--stats"] (by simp; scalar_tac)

theorem truncated (x : Str) (hx : x = toStr "-o" ∨ x = toStr "-z") :
    ∃ out, BeforeAmbiguous (probe x) out ∧ out.val = [x] ∧ out ≠ probe x := by
  let s := probe x
  obtain ⟨i,_,one,first,tail,_⟩ := stepEnum s 0#usize x [toStr "--stats"] rfl
  obtain ⟨j,_,_,second,_,_⟩ := stepEnum s i (toStr "--stats") [] tail
  have good := (ordinary false x (by rcases hx with rfl|rfl <;> simp [argv])).2
  have flag : core.str.Str.starts_with core.str.pattern.PatternChar x '-' = ok true := by
    rcases hx with rfl|rfl <;> simp only [core.str.Str.starts_with,ok.injEq] <;> decide +kernel
  have bare : core.str.Str.contains core.str.pattern.PatternChar x '=' = ok false := by
    rcases hx with rfl|rfl <;> simp only [core.str.Str.contains,ok.injEq] <;> decide +kernel
  have stats : switch.ignore_in_relink (toStr "--stats") = ok true := by
    simp [switch.ignore_in_relink,core.str.traits.PartialEqStr.eq]
  have n : i.val = 1 := one
  have cut : ∃ out, core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨i⟩ s = ok out ∧
      out.val = [x] := by
    simp [core.slice.index.SliceIndexRangeToUsizeSlice.index,n,s,probe,List.slice]
  obtain ⟨out,ran,len⟩ := cut
  refine ⟨out,beginLoop _ _ (.option first good flag bare optionPath
    (.cut second stats cutPath ran)),len,?_⟩
  intro eq
  simp [eq,probe] at len

theorem rejects (x : Str) (hx : x = toStr "-o" ∨ x = toStr "-z") :
    ¬BeforeAmbiguous (probe x) (probe x) := by
  obtain ⟨_,cut,_,ne⟩ := truncated x hx
  exact fun whole => ne (unique cut whole)

/-- The -R switch asks the file predicate about
its operand. Check the candidate before any foreign call. -/
theorem namedSwitch :
    project.call_mut (probe (toStr "-R")) (0#usize,toStr "-R") =
      ok (some (0#usize,toStr "--stats"),probe (toStr "-R")) := by
  obtain ⟨i,inc,one,_,_,_⟩ := stepEnum (probe (toStr "-R")) 0#usize
    (toStr "-R") [toStr "--stats"] rfl
  have n : i.val = 1 := one
  have wrap : Std.Usize.wrapping_add 0#usize 1#usize = i := by
    apply UScalar.eq_of_val_eq
    rw [Std.Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt] <;>
      first | scalar_tac | rw [UScalar.size_def]; scalar_tac
  simp [bald_args_script_files.symbols.named.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0Shared1StrOptionPairUsizeShared2Str.call_mut,
    core.str.traits.PartialEqStr.eq]
  have lifted : lift (Std.Usize.wrapping_add 0#usize 1#usize) = ok i := by rw [wrap, lift]
  clear wrap
  simp only [*]
  simp [core.slice.Slice.get, core.slice.index.Usize.get, probe, n]

#print axioms unique
#print axioms rejects
#print axioms namedSwitch
#print axioms truncated
#print axioms complete
#print axioms ambiguous
end DriverParseFront
