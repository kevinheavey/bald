import DriverPostApplyCommand
import DriverPostEditEntry

/-! Normal serial arm of finish_link_expanded. The operand table is the
same extraction as DriverPostEdit. DriverPostApply's MIR verifier checks
closure #18, including its mutable slice conversion and call to apply.
We start after dependency reporting. No unwind or alias semantics. -/
namespace DriverPostDispatch
open Aeneas.Control Data Control_bald_elf_finish
open DriverPostEdit (localName entryView)
open DriverPostApply (Captured atCall applied pair)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def serialView (serial : Bool) : View Nat where
  entry := 491
  emit pc _ := [pc]
  stop pc := pc == 504
  onEdge pc edge := match pc, edge with
    | _, .jump => some []
    | 492, .arm tag => if tag == (if serial then "true" else "false") then some [] else none
    | _, _ => none

theorem dispatch_paths (serial : Bool) :
    traces fn_postEdit (serialView serial) 10 = some [
      if serial then [491,492,493,494,495,496,497,504] else [491,492,502,503,504]] := by
  rw [← Array.toArray_toList (xs := fn_postEdit)]
  simp only [fn_postEdit, Array.toList_append, List.append_assoc]
  cases serial <;> rfl

/-- All writes, including the unused comparison for parallel replay.
The positions of common, elf, timer and both mutable borrows matter. -/
def captures : List String :=
  ["&(*_3)", "&(*(*_153).common)", "&(*(*_153).elf)", "&_25", "&" ++ localName 603,
   "&_27", "&uniq (*_6)", "&(*_4)", "&_24", "&_30.libraries", "&_21",
   "&" ++ localName 559, "&mut " ++ localName 602, "&mut " ++ localName 601]

private def mv (n : Nat) : Arg := .move (localName n) .other

private def ctor (k lo count : Nat) :=
  "bald_elf_finish::finish_link_expanded::{closure#" ++ toString k ++ "}<" ++
    String.intercalate ", " ((List.range count).map fun i => "'" ++ toString (lo+i)) ++ ">"

def callMut :=
  "bald_elf_finish::finish_link_expanded::{impl core::ops::function::FnMut<(&'_30 bald_par::Par,)> for bald_elf_finish::finish_link_expanded::{closure#18}<'link, " ++
  String.intercalate ", " ((List.range 29).map fun i => "'_" ++ toString (i+1)) ++ ">}::call_mut"

def mapPlan := "core::option::{core::option::Option<T>}::map"
def tryBranch := "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch"

def writes (t : Table) : Option (List Write) := do
  return (← [491,492,493,494,495,496,497,504].mapM t.row?).flatten

private def promoted := if DriverPostEdit.checked then "_2120" else "_2118"

def serialWrites : List Write :=
  captures.zipIdx.map (fun (s,i) => ⟨localName (898+i), .other s⟩) ++
  [⟨localName 897, .construct (ctor 18 11745 30) none ((List.range 14).map fun i => mv (898+i))⟩,
   ⟨localName 913, .other "&(*(*_153).common).icf"⟩,
   ⟨promoted, .use (.read "bald_elf_finish::finish_link_expanded::{promoted_const#8}<'11780, '11781, '11782, '11783, '11784, '11785, '11786, '11787, '11788>" .other)⟩,
   ⟨localName 914, .other ("&(*" ++ promoted ++ ")")⟩,
   ⟨localName 912, .call "bald_args_common::{impl core::cmp::PartialEq<bald_args_common::IcfArg> for bald_args_common::IcfArg}::eq" [mv 913, mv 914]⟩,
   ⟨localName 918, .use (.copy (localName 275) .bool)⟩,
   ⟨localName 920, .use (mv 860)⟩,
   ⟨localName 922, .other "&(*_1)"⟩,
   ⟨localName 921, .construct (ctor 19 11819 12) none [mv 922]⟩,
   ⟨localName 919, .call mapPlan [mv 920, mv 921]⟩,
   ⟨localName 873, .use (mv 919)⟩,
   ⟨localName 923, .other ("&mut " ++ localName 897)⟩,
   ⟨localName 925, .other "&(*_1)"⟩,
   ⟨localName 924, .construct "()<&'13027 bald_par::Par>" none [mv 925]⟩,
   ⟨localName 917, .call callMut [mv 923, mv 924]⟩,
   ⟨localName 916, .call tryBranch [mv 917]⟩]

theorem operands : writes data_fn_postEdit = some serialWrites := by rfl

/-- Check the serial switch against the copied local, then the conditional
drop of the old replay value and that of the moved-from
temporary. Neither invokes a payload destructor on the absent path. -/
theorem drops :
    [492,494,495].map DriverPostEdit.block = [
      some ⟨[.assign (localName 918) ("copy " ++ localName 275)],
        .switch (.value ("move " ++ localName 918)) [("true",493),("false",502)] none⟩,
      some ⟨[.drop ("conditional_drop[core::option::Option::{impl core::marker::Destruct for core::option::Option<T>}::drop_glue<'12914, bald_symbol_insertion::Replayed>] " ++ localName 873 ++ " -> bb495 (unwind: bb498)")], .jump 495⟩,
      some ⟨[.assign (localName 873) ("move " ++ localName 919),
        .drop ("conditional_drop[core::option::Option::{impl core::marker::Destruct for core::option::Option<T>}::drop_glue<'13024, bald_symbol_insertion::Replayed>] " ++ localName 919 ++ " -> bb496 (unwind: bb1819)")], .jump 496⟩] := by
  unfold DriverPostEdit.block
  rw [← Array.toArray_toList (xs := fn_postEdit)]
  simp only [fn_postEdit, Array.toList_append, List.append_assoc]
  rfl

#print axioms dispatch_paths
#print axioms operands
#print axioms drops
end DriverPostDispatch
