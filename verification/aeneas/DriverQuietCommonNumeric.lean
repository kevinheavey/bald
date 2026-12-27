import Control_bald_elf_absolute_assignments
import DriverResolutionStateControl
import LinkEvaluate

/-! Control for the remaining mutable resolution call at run bb762.
Selector: -control-function numeric=numeric_assignments
on bald_elf_absolute_assignments.ullbc. Check the address-taking assignments of
formal _2 on both sides of the empty-slice test. Borrow discipline
and the library effects on the borrowed vector remain Rust contracts. -/
namespace LinkReference.Equivalence.DriverQuietCommon
open Aeneas.Control Control_bald_elf_absolute_assignments
open bald_undefined_diagnose.DriverResolutionState
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def emptyGNU : Test → Option Choice
  | .value "move _4" => some (.arm "false")
  | .value "move _5" => some (.arm "true")
  | _ => none

theorem noNumbers :
    walk fn_numeric.toList emptyGNU 13 7 0 = some [0,1,2,3,4,13] ∧
    [0,1,2,3,4,13].flatMap (ops fn_numeric.toList) =
      [.assign "_4" "copy _3",
       .assign "_6" "&(*_1) with_metadata(read _1.metadata)",
       .call "_5" "core::slice::{[T]}::is_empty<'62, (alloc::string::String, u64)>(move _6)",
       .assign "_0" "()"] ∧ fn_numeric.toList[13]?.join.map Block.exit = some .ret := by
  exact ⟨rfl,rfl,rfl⟩

/-- Survey also the cold loop. Filter by the exact dereferenced
formal, retaining both shared and mutable address expressions. -/
private def mentions : List Char → Bool
  | [] => false
  | c::cs => "(*_2)".toList.isPrefixOf (c::cs) || mentions cs

private def touches : Op → Bool
  | .assign p v => mentions p.toList || mentions v.toList
  | _ => false

theorem numericLoans :
    ((fn_numeric.toList.filterMap id).flatMap Block.ops).filter touches =
      [.assign "_39" "&mut (*_2).absolute_assigned",
       .assign "_41" "&two-phase-mut (*_2).absolute_assigned",
       .assign "_16" "&(*_2)",
       .assign "_23" "&(*_2).globals",
       .assign "_34" "&two-phase-mut (*_2).absolute_assigned"] := by
  kernel_rfl

#print axioms noNumbers
#print axioms numericLoans
end LinkReference.Equivalence.DriverQuietCommon
