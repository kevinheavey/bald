import DriverIntakeBothCommand
import Control_bald_output_split_map

/-! The additional blocks reached with neither strip flag set. Use the
same typed control tables as DriveSetup, plus the actual while_writing
callee. Normal PathBuf deref, Option and drop semantics. -/
namespace LinkReference.Equivalence.DriverIntakeBoth
open Aeneas.Control Data DriverDriveSites
open DriverDriveSetup (walk)
open Control_bald_output_split_map Control_bald_elf_driver

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def splitRows (p : Aeneas.Control.Program) (t : Table) : Bool :=
  walk p t 0 none [
    ⟨0,.straight,[⟨"_3",.other "&(*_1).diagnostics.separate_debug_file"⟩,
      ⟨"_2",.call "core::option::{core::option::Option<T>}::as_deref" [.move "_3" .other]⟩],0⟩,
    ⟨1,.straight,[⟨"_5",.other "&(*_1)"⟩,
      ⟨"_4",.construct "bald_output_split_map::while_writing::{closure}<'19, '20, '21>" none
        [.move "_5" .other]⟩,
      ⟨"_0",.call "core::option::{core::option::Option<T>}::filter"
        [.move "_2" .other,.move "_4" .other]⟩],0⟩,
    ⟨2,.straight,[],0⟩]

def morePre (p : Aeneas.Control.Program) (t : Table) : Bool :=
  walk p t 13 (some 16) [
    ⟨13,.straight,[⟨"_41",.other "&(*(*_2).elf)"⟩,
      ⟨"_40",.call "bald_output_split_map::while_writing" [.move "_41" .other]⟩],0⟩,
    ⟨14,.straight,[⟨"_39",.other "&_40"⟩,
      ⟨"_36",.call "core::option::{core::option::Option<T>}::is_some" [.move "_39" .other]⟩],0⟩,
    ⟨15,.straight,[],0⟩]

def moreParse (p : Aeneas.Control.Program) (t : Table) : Bool :=
  walk p t 7 (some 8) [⟨7,.straight,[⟨"_4",.use (.bool false)⟩],0⟩] &&
  walk p t 17 (some 22) [
    ⟨17,.straight,[⟨"_28",.use (.copy "(*(*_2).elf).output_kind" .other)⟩,
      ⟨"_27",.call "bald_args_elf::{bald_args_elf::OutputKind}::is_relocatable"
        [.move "_28" .other]⟩],0⟩,
    ⟨18,.flag "move _27" false,[],0⟩,
    ⟨21,.straight,[⟨"_25",.use (.copy "_16" .bool)⟩],0⟩]

theorem rows :
    splitRows fn_writing data_fn_writing = true ∧ morePre fn_pre data_fn_pre = true ∧
    moreParse fn_configure data_fn_configure = true := by decide +kernel

/-- The caller uses is_some on the returned Option. No assumption on
the filter closure is needed for separate_debug_file = None. -/
def split (path : Option String) (keep : String → Bool) : Option Bool :=
  if splitRows fn_writing data_fn_writing && morePre fn_pre data_fn_pre then
    some ((path.map id).filter keep).isSome
  else none

theorem noSplit (keep : String → Bool) : split none keep = some false := by
  rw [split,rows.1,rows.2.1]
  rfl

def configure (debug all : Bool) : Flow Nat :=
  lower fn_configure [(5,5),(6,6),(7,7),(9,9),(16,16),(17,17),(20,20),(21,21),(22,22)]
    [(0,flag debug),(1,flag all),(2,flag false),(10,flag false),
     (16,flag (debug || all)),(18,flag false),(23,flag false),(30,.other),(48,flag false)] 64 0

/-- At 7 or 6 assign defer_debug. At 9 set_section_policy receives
GC and that value. At 21 use the compression comparison from bb13,
at 20 use false. At 22 pass the result to set_overlap_debug. -/
def policies (debug all different : Bool) : Option (Bool × Bool × Bool) :=
  if configureRows fn_configure data_fn_configure && moreParse fn_configure data_fn_configure then
    (configure debug all).execute (fun pc s => match pc with
      | 5 | 16 | 17 | 22 => some s
      | 6 => some (true,s.2)
      | 7 => some (false,s.2)
      | 9 => some (s.1,false,s.2.2)
      | 20 => some (s.1,s.2.1,false)
      | 21 => some (s.1,s.2.1,different)
      | _ => none) (fun _ => none) (false,true,true)
  else none

theorem parsePolicy (b different : Bool) :
    policies (stripDebug (settings b)) (stripAll (settings b)) different =
      some (b,false,!b && different) := by
  rw [(flags b).2.2.1,(flags b).2.1,policies,configureOperands,rows.2.2]
  cases b <;> cases different <;> decide +kernel

def prepSites (debug all : Bool) : Flow Nat :=
  lower fn_pre [(12,12),(14,14),(22,22),(23,23)]
    [(10,flag debug),(11,flag all),(16,flag false),(18,flag true)] 40 0

theorem preFlow (b : Bool) :
    prepSites false b = .emit (if b then 12 else 14) (.emit 22 (.emit 23 .ret)) := by
  cases b <;> decide +kernel

#print axioms rows
#print axioms noSplit
#print axioms parsePolicy
#print axioms preFlow
end LinkReference.Equivalence.DriverIntakeBoth
