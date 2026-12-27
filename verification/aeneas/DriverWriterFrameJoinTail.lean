import DriverWriterFrameJoinFlow

/-! Follow the result of attach_eh_frame into DynShape. A missing ID
takes the referenced check, whose true arm could synthesize a section.
Project only the ordinary GNU arm without that insertion. Unrelated
calls between the branch and return must succeed normally. -/
open Aeneas.Control Aeneas.Control.Data Control_bald_layout_shape
namespace LinkReference.Equivalence.DriverWriterFrameJoin
open DriverNoDynamicInfo (field moved)
open Flow
set_option maxHeartbeats 5000000
set_option maxRecDepth 24576

def attached :=
  moved data_fn_tail 0 "_8" "_6.bin" && moved data_fn_tail 0 "_9" "_6.shape" &&
  at? data_fn_tail 0 "_13" == some (.other "&mut _9.8") &&
  at? data_fn_tail 0 "_12" == some (.other "&two-phase-mut (*_13)") &&
  at? data_fn_tail 0 "_11" == some (.call "core::mem::take" [.move "_12" .other]) &&
  at? data_fn_tail 1 "_18" == some (.other "&mut _8.outsecs") &&
  at? data_fn_tail 1 "_17" == some (.other "&two-phase-mut (*_18)") &&
  at? data_fn_tail 1 "_20" == some (.other "&mut _11") &&
  at? data_fn_tail 1 "_19" == some (.other "&two-phase-mut (*_20)") &&
  at? data_fn_tail 1 "_21" == some (.use (.copy "(*_4).eh_frame_hdr" .bool)) &&
  at? data_fn_tail 1 "_22" == some (.use (.copy "(*_4).assign.sections.lld" .bool)) &&
  at? data_fn_tail 1 "_23" == some (.other "&(*_5)") &&
  at? data_fn_tail 1 "_24" == some (.use (.copy "_7" .other)) &&
  at? data_fn_tail 1 "_16" == some (.call "bald_layout_unwind::attach_eh_frame"
    [.move "_17" .other,.move "_19" .other,.move "_21" .bool,.move "_22" .bool,
      .move "_23" .other,.move "_24" .other]) &&
  jump fn_tail 0 1 && jump fn_tail 1 2 && jump fn_tail 2 3 &&
  at? data_fn_tail 2 "_28" == some (.other "&_9.9") &&
  at? data_fn_tail 2 "_27" == some (.call "core::option::{core::option::Option<T>}::is_none"
    [.move "_28" .other])

def readId (dst : String) (ids : Slot × Slot) : Option Slot := do
  let .use (.move a .other) ← at? data_fn_tail 2 dst | none
  let .use (.copy b .other) ← at? data_fn_tail 2 a | none
  let .use (.copy src .other) ← at? data_fn_tail 2 b | none
  if src == "_16.0" then some ids.1 else if src == "_16.1" then some ids.2 else none

def referencedSite :=
  edge fn_tail 3 (.value "move _27") "true" == some 4 &&
  at? data_fn_tail 4 "_32" == some (.other "&(*_3) with_metadata(read _3.metadata)") &&
  at? data_fn_tail 4 "_36" == some (.other "&_8.placements") &&
  at? data_fn_tail 4 "_35" == some (.other "&(*_36)") &&
  at? data_fn_tail 4 "_34" == some (.call
    "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref" [.move "_35" .other]) &&
  at? data_fn_tail 5 "_33" == some (.other "&(*_34) with_metadata(read _34.metadata)") &&
  at? data_fn_tail 5 "_31" == some (.call "bald_layout_unwind::referenced"
    [.move "_32" .other,.move "_33" .other]) &&
  at? data_fn_tail 6 "_30" == some (.call
    "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch"
    [.move "_31" .other]) &&
  jump fn_tail 4 5 && jump fn_tail 5 6 && jump fn_tail 6 7 &&
  edge fn_tail 7 (.variant "_30") "core::ops::control_flow::ControlFlow::Continue" == some 8 &&
  at? data_fn_tail 8 "_39" == some (.use (.copy "(_30 as variant core::ops::control_flow::ControlFlow::Continue)._0" .bool)) &&
  at? data_fn_tail 8 "_29" == some (.use (.copy "_39" .bool)) &&
  jump fn_tail 12 13 && jump fn_tail 13 27

def gnuReturn :=
  at? data_fn_tail 27 "_46" == some (.use (.copy "(*_4).assign.sections.lld" .bool)) &&
  edge fn_tail 27 (.value "move _46") "false" == some 37 &&
  moved data_fn_tail 51 "_97" "_9" &&
  field data_fn_tail 51 "_95" 1 == some (.move "_97" .other) &&
  (match at? data_fn_tail 54 "_0" with
   | some (.construct _ (some 0) [.move "_95" .other]) => true
   | _ => false)

def through (ids : Slot × Slot) (refs : Option Bool) : Option (Slot × Slot) := do
  guard (attached && gnuReturn)
  let frame ← readId "_9.9" ids
  let hdr ← readId "_9.10" ids
  if frame.isNone then
    guard referencedSite
    let found ← refs
    guard (edge fn_tail 8 (.value "move _29") (if found then "true" else "false") == some 12)
  else
    guard (edge fn_tail 3 (.value "move _27") "false" == some 26 && jump fn_tail 26 27)
  storeIds (frame,hdr)

theorem sites : attached = true ∧ referencedSite = true ∧ gnuReturn = true := by decide +kernel

theorem absentPath :
    through (none,none) (some false) = some (none,none) ∧
    through (none,none) (some true) = none ∧ through (none,none) none = none := by
  unfold through
  rw [sites.1,sites.2.1,sites.2.2]
  exact ⟨copied _,rfl,rfl⟩

theorem presentPath (i : Aeneas.Std.U32) (h : Slot) (refs : Option Bool) :
    through (some i,h) refs = some (some i,h) := by
  unfold through
  rw [sites.1,sites.2.2]
  exact copied _

#print axioms sites
#print axioms absentPath
#print axioms presentPath
end LinkReference.Equivalence.DriverWriterFrameJoin
