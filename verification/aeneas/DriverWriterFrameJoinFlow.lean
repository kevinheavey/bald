import DriverWriterFrameJoinStores
import Control_bald_layout_unwind
import Control_bald_layout_shape

/-! Project the early continue in referenced and the GNU stores in
prepare_tail. The input to each any is arbitrary: we never assume that
eh_frame_sections is empty. Use normal zip, get, any, is_some_and,
PlacementTarget equality, Result::branch and dereference semantics.
A path outside this slice returns no observation, including the path
which would inspect the symbol table.

Extra selectors for scripts/aeneas-control.sh control_program
layout-unwind +referenced bald_layout_unwind::referenced
layout-unwind +table referenced*::call @|section: usize| placements.get(section)
layout-unwind +target referenced*::{closure}::{closure}*::call_once @|p| p.out_sec == EH_FRAME_SEC
layout-unwind +tag referenced*::{closure}::{closure}*promoted_const*
layout-shape +tail bald_layout_shape::prepare_tail
-/
open Aeneas Aeneas.Std Aeneas.Control Aeneas.Control.Data
open Control_bald_layout_unwind Control_bald_layout_shape
namespace LinkReference.Equivalence.DriverWriterFrameJoin
namespace Flow
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def exitAt (p : Aeneas.Control.Program) (n : Nat) := (block p n).map Block.exit

def edge (p : Aeneas.Control.Program) (n : Nat) (test : Test) (label : String) : Option Nat := do
  let .switch t arms _ ← exitAt p n | none
  guard (t == test)
  arms.lookup label

def jump (p : Aeneas.Control.Program) (a b : Nat) := exitAt p a == some (.jump b)

def comparison :=
  at? data_fn_table 0 "_3" == some (.use (.move "_2.0" .usize)) &&
  at? data_fn_table 0 "_5" == some (.other "&(*(*_1)._0) with_metadata(read (*_1)._0.metadata)") &&
  at? data_fn_table 0 "_6" == some (.use (.copy "_3" .usize)) &&
  at? data_fn_table 0 "_4" == some (.call "core::slice::{[T]}::get" [.move "_5" .other,.move "_6" .usize]) &&
  jump fn_table 0 1 &&
  at? data_fn_table 1 "_7" == some (.construct
    "bald_layout_unwind::referenced::{closure}::{closure}<'29, '30, '31, '32, '33, '34>" none []) &&
  at? data_fn_table 1 "_0" == some (.call "core::option::{core::option::Option<T>}::is_some_and"
    [.move "_4" .other,.move "_7" .other]) &&
  jump fn_table 1 2 && exitAt fn_table 2 == some .ret &&
  at? data_fn_target 0 "_3" == some (.use (.move "_2.0" .other)) &&
  at? data_fn_target 0 "_4" == some (.other "&(*_3).out_sec") &&
  at? data_fn_target 0 "_6" == some (.use (.read
    "bald_layout_unwind::referenced::{closure}::{closure}::{promoted_const}<'12, '13, '14, '15, '16, '_5>" .other)) &&
  at? data_fn_target 0 "_5" == some (.other "&(*_6)") &&
  at? data_fn_target 0 "_0" == some (.call
    "bald_layout_placement::{impl core::cmp::PartialEq<bald_layout_placement::PlacementTarget> for bald_layout_placement::PlacementTarget}::eq"
    [.move "_4" .other,.move "_5" .other]) &&
  jump fn_target 0 1 && exitAt fn_target 1 == some .ret &&
  block fn_tag 0 == some ⟨[.assign "_1" "read bald_layout_placement::EH_FRAME_SEC",
    .assign "_0" "&_1"],.ret⟩

def setup :=
  at? data_fn_referenced 0 "_6" == some (.other "&(*_1) with_metadata(read _1.metadata)") &&
  at? data_fn_referenced 0 "_5" == some (.call "core::slice::{[T]}::iter" [.move "_6" .other]) &&
  at? data_fn_referenced 1 "_7" == some (.use (.copy "_2" .other)) &&
  at? data_fn_referenced 1 "_4" == some (.call "core::iter::traits::iterator::Iterator::zip"
    [.move "_5" .other,.move "_7" .other]) &&
  at? data_fn_referenced 2 "_3" == some (.call
    "core::iter::traits::collect::{impl core::iter::traits::collect::IntoIterator<Clause0_Item, I> for I}::into_iter"
    [.move "_4" .other]) &&
  at? data_fn_referenced 3 "_8" == some (.use (.move "_3" .other)) &&
  at? data_fn_referenced 4 "_11" == some (.other "&mut _8") &&
  at? data_fn_referenced 4 "_10" == some (.other "&two-phase-mut (*_11)") &&
  at? data_fn_referenced 4 "_9" == some (.call
    "core::iter::adapters::zip::{impl core::iter::traits::iterator::Iterator<(Clause0_Item, Clause1_Item)> for core::iter::adapters::zip::Zip<A, B>}::next"
    [.move "_10" .other]) &&
  [0,1,2,3,4].all (fun pc => jump fn_referenced pc (pc+1)) &&
  edge fn_referenced 5 (.variant "_9") "core::option::Option::Some" == some 7 &&
  at? data_fn_referenced 7 "_12" == some (.use (.copy "(_9 as variant core::option::Option::Some)._0.0" .other)) &&
  at? data_fn_referenced 7 "_13" == some (.use (.copy "(_9 as variant core::option::Option::Some)._0.1" .other)) &&
  at? data_fn_referenced 7 "_15" == some (.other "&(*(*_13)) with_metadata(read (*_13).metadata)") &&
  DriverNoDynamicInfo.field data_fn_referenced 7 "_14" 0 == some (.move "_15" .other) &&
  at? data_fn_referenced 7 "_19" == some (.other "&(*(*_12))") &&
  at? data_fn_referenced 7 "_18" == some (.call
    "bald_input_types::{bald_input_types::ObjectFile<'link>}::eh_frame_sections" [.move "_19" .other]) &&
  jump fn_referenced 7 8 && jump fn_referenced 8 9 &&
  at? data_fn_referenced 8 "_17" == some (.other "&two-phase-mut _18") &&
  at? data_fn_referenced 8 "_20" == some (.use (.copy "_14" .other)) &&
  at? data_fn_referenced 8 "_16" == some (.call "core::iter::traits::iterator::Iterator::any"
    [.move "_17" .other,.move "_20" .other])

def finish : Option Bool := do
  let pc ← edge fn_referenced 5 (.variant "_9") "core::option::Option::None"
  let .construct "core::result::Result<bool, anyhow::Error>" (some 0) [.bool b] ←
    at? data_fn_referenced pc "_0" | none
  guard (jump fn_referenced pc 41 && block fn_referenced 41 == some ⟨[],.ret⟩)
  return b

def backEdge (hit : Bool) : Bool :=
  let pc := edge fn_referenced 9 (.value "move _16") (if hit then "true" else "false")
  (pc.bind (block fn_referenced)) == some ⟨[],.jump 4⟩

def walk (tag : Std.U32) : List (List Nat × List Std.U32) → Option Bool
  | [] => finish
  | (indices,words) :: rest =>
    if backEdge (indices.any fun i => words[i]?.any (· == tag)) then walk tag rest else none

def referenced (tag : Std.U32) (candidates : List (List Nat)) (words : List (List Std.U32)) :=
  if comparison && setup then walk tag (candidates.zip words) else none

theorem checked : comparison = true ∧ setup = true ∧ finish = some false ∧
    backEdge false = true ∧ backEdge true = false := by decide +kernel

theorem miss (tag : Std.U32) (candidates : List (List Nat)) (words : List (List Std.U32))
    (no : ∀ row ∈ words, ∀ word ∈ row, word ≠ tag) :
    referenced tag candidates words = some false := by
  unfold referenced
  rw [checked.1,checked.2.1, Bool.and_self, ite_eq_left rfl]
  induction words generalizing candidates with
  | nil => simpa [walk] using checked.2.2.1
  | cons row rest ih =>
    cases candidates with
    | nil => exact checked.2.2.1
    | cons js cs =>
      have empty : (js.any fun i => row[i]?.any (· == tag)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨i,_,hit⟩ := List.any_eq_true.mp h
        cases at_ : row[i]? with
        | none => simp [at_] at hit
        | some x =>
          have ne := no row (by simp) x (List.mem_of_getElem? at_)
          simp [at_,ne] at hit
      rw [List.zip_cons_cons,walk,empty,checked.2.2.2.1,ite_eq_left rfl]
      exact ih cs fun r m => no r (List.mem_cons_of_mem _ m)

theorem entered (tag : Std.U32) : referenced tag [[0]] [[tag]] = none := by
  simp [referenced,checked.1,checked.2.1,walk,checked.2.2.2.2]

#print axioms checked
#print axioms miss
#print axioms entered
end Flow
end LinkReference.Equivalence.DriverWriterFrameJoin
