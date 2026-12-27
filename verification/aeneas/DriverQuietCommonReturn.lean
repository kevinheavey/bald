import DriverPostEditFrame
import LinkEvaluate
import DriverResolutionStateControl
import DriverPostEditCarry

/-! Normal success edge from diagnosis. No GC report, no script.
Keep the sole mutable call and the subsequent shared loan distinct.
As in DriverResolutionState, omit destructor labels from instructions.
The normal conditional drops of moved locals do not own their payloads. -/
namespace LinkReference.Equivalence.DriverQuietCommon
open Aeneas.Control Data Control_bald_elf_finish_resolution Control_bald_elf_finish
open bald_undefined_diagnose.DriverResolutionState
open DriverPostEdit (localName writesAt)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def normal : Test → Option Choice
  | .variant "_666" | .variant "_255" | .variant "_73" => some .other
  | _ => none

def tailBlocks := [489,559,560,696,762,763,764,765,766,767]

theorem normalReturn :
    walk fn_run.toList normal 767 12 489 = some tailBlocks ∧
    tailBlocks.flatMap (instructions fn_run.toList) =
      [.assign "_888" "&(*_9.defsyms) with_metadata(read _9.defsyms.metadata)",
       .assign "_890" "&mut _264",
       .assign "_889" "&two-phase-mut (*_890)",
       .assign "_891" "copy _9.symbols.ld_lld",
       .call "_887" "bald_elf_absolute_assignments::numeric_assignments<'11065, '11066, '11067>(move _888, move _889, move _891)",
       .assign "_893" "&(*_1)",
       .assign "_894" "&(*_3)",
       .assign "_895" "&(*_21) with_metadata(read _21.metadata)",
       .assign "_897" "&_264",
       .assign "_896" "&(*_897)",
       .assign "_899" "&(*_22) with_metadata(read _22.metadata)",
       .assign "_900" "copy _25",
       .assign "_898" "(move _899, move _900)",
       .assign "_901" "copy _9.symbols.ld_lld",
       .assign "_902" "copy _14",
       .call "_892" "bald_elf_common_policy::warnings::warn_common<'11463, '11464, '11465, '11466, '11467, '11468, '11469, '11470, '11471>(move _893, move _894, move _895, move _896, move _898, move _901, move _902)",
       .assign "_904" "move _30",
       .assign "_905" "move _264",
       .assign "_906" "move _249",
       .assign "_903" "bald_elf_finish_resolution::resolution::ResolutionOutput { discarded: move _904, resolution: move _905, pre_core: move _906 }",
       .assign "_0" "core::result::Result::Ok { _0: move _903 }"] := by
  simp only [fn_run,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl⟩

/-- The normal validation, no dependency report and GNU arm up to
closure construction. Only direct stores to the observed locals and
their fields. Explicitly check their borrow sites separately. -/
def window := List.range' 437 10 ++ List.range' 450 15 ++ [467,468,469,490]

private def mentions (key : List Char) : List Char → Bool
  | [] => false
  | c::cs => key.isPrefixOf (c::cs) || mentions key cs

def accesses : Option (List Write × List Write × List Write) := do
  let rows ← window.mapM data_fn_postEdit.row?
  let w := rows.flatten
  let borrows := w.filter fun x => match x.value with
    | .other s => mentions (localName 601).toList s.toList || mentions (localName 602).toList s.toList
    | _ => false
  return (writesAt w (localName 601),writesAt w (localName 602),borrows)

private def moved (dst src : String) : Write := ⟨dst,.use (.move src .other)⟩

theorem footprint : accesses = some (
    [moved (localName 601) (localName 604 ++ ".discarded")],
    [moved (localName 602) (localName 604 ++ ".resolution"),
     moved (localName 602 ++ ".lazy_definitions") (localName 842),
     moved (localName 602 ++ ".lazy_default_versions") (localName 843)],
    [823,859,867].map fun i => ⟨localName i,.other ("&" ++ localName 602)⟩) := by
  kernel_rfl

/-- The GNU edge skips the nonempty-name test. bool::then receives
false and the old replay slot is initialized to None before dispatch. -/
theorem absentPlan :
    DriverPostEdit.block 464 = some ⟨[.assign (localName 862)
      "copy (*(*_153).elf).linking.ld_lld"],
      .switch (.value ("move " ++ localName 862)) [("true",465),("false",467)] none⟩ ∧
    DriverPostEdit.block 467 = some ⟨[.assign (localName 861) "const false"],.jump 468⟩ ∧
    at? data_fn_postEdit 468 (localName 860) =
      some (.call "core::bool::{bool}::then"
        [.move (localName 861) .bool,.move (localName 865) .other]) ∧
    at? data_fn_postEdit 469 (localName 873) =
      some (.construct "core::option::Option<bald_symbol_insertion::Replayed>" (some 0) []) := by
  unfold DriverPostEdit.block
  rw [← Array.toArray_toList (xs := fn_postEdit)]
  simp only [fn_postEdit,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,by kernel_rfl,by kernel_rfl⟩

#print axioms absentPlan
#print axioms normalReturn
#print axioms footprint
end LinkReference.Equivalence.DriverQuietCommon
