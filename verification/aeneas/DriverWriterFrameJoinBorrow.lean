import DriverWriterFrameJoinBridge
import Control_bald_output_eh_record

/-! The Option::map in EhLayout::new. Project only sections, the first
operand read by write_eh_frame. All the other fields of this separate
extraction come from the caller and are immaterial on the None arm.

Additional selectors for scripts/aeneas-control.sh control_program
output-eh-record +new_ *::new @sections: layout.synthetic.eh_sec.map
output-eh-record +pack *new*::call_once @|frame| FrameSections { frame, header: layout.synthetic.eh_hdr_sec }
-/
open Aeneas Aeneas.Std Aeneas.Control.Data Control_bald_output_eh_record
open HeaderHandover
namespace LinkReference.Equivalence.DriverWriterFrameJoin
open DriverNoDynamicInfo (field)
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def newSite :=
  at? data_fn_new_ 1 "_14" == some (.other "&(*_1)") &&
  field data_fn_new_ 1 "_13" 0 == some (.move "_14" .other) &&
  at? data_fn_new_ 1 "_11" == some (.call "core::option::{core::option::Option<T>}::map"
    [.move "_12" .other,.move "_13" .other]) &&
  field data_fn_new_ 11 "_0" 3 == some (.move "_11" .other) &&
  at? data_fn_pack 0 "_3" == some (.use (.move "_2.0" .other)) &&
  at? data_fn_pack 0 "_4" == some (.use (.copy "_3" .other)) &&
  field data_fn_pack 0 "_0" 0 == some (.move "_4" .other) &&
  field data_fn_pack 0 "_0" 1 == some (.move "_5" .other)

variable {δ υ : Type} [bald_output_header_layout.Foreign δ] [bald_output_apply_eh.Foreign υ]

def fromLayout (x : HeaderHandover.Layout (σ := δ)) : String → Option Slot
  | "(*_1).synthetic.eh_sec" | "(*_1._0).synthetic.eh_sec" => some x.synthetic.eh_sec
  | "(*_1).synthetic.eh_hdr_sec" | "(*_1._0).synthetic.eh_hdr_sec" => some x.synthetic.eh_hdr_sec
  | _ => none

def borrowed (base : DriverProductionFramesWriter.Layout υ) (x : HeaderHandover.Layout (σ := δ)) :
    Option (DriverProductionFramesWriter.Layout υ) := do
  guard newSite
  let .use (.copy src .other) ← at? data_fn_new_ 1 "_12" | none
  let id ← fromLayout x src
  let sections : Option bald_output_apply_eh.bald_output_eh_record.FrameSections ← match id with
    | none => some none
    | some frame => do
      let .use (.copy cap .other) ← at? data_fn_pack 0 "_5" | none
      let header ← fromLayout x cap
      pure (some { frame, header })
  return {base with sections}

theorem newSite_ok : newSite = true := by decide +kernel

theorem borrowed_eq (base : DriverProductionFramesWriter.Layout υ) (x : HeaderHandover.Layout (σ := δ)) :
    borrowed base x = some (W.withIds base (idsOf x)) := by
  have src : at? data_fn_new_ 1 "_12" = some (.use (.copy "(*_1).synthetic.eh_sec" .other)) := by
    decide +kernel
  have cap : at? data_fn_pack 0 "_5" = some (.use (.copy "(*_1._0).synthetic.eh_hdr_sec" .other)) := by
    decide +kernel
  cases h : x.synthetic.eh_sec <;>
    simp [borrowed,newSite_ok,src,cap,fromLayout,idsOf,DriverProductionFramesWriter.withIds,h]

#print axioms newSite_ok
#print axioms borrowed_eq
end LinkReference.Equivalence.DriverWriterFrameJoin
