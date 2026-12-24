import LinkMutationMachine

/-! Values for the equal-slot window and selective branches of PatchImage::commit.
Distinguish the validated output from the entire reserved slot even
though they are the same length in this branch. -/
namespace LinkPatch.Mutation.Commit
open Aeneas.Control.Data

inductive V where
  | image | path | file | map | arch | ranges | validated | lld
  | par | tx | mode | cache | location | release | pair | operations | buildId
  | empty | noId | unchanged | clean
  | proved | proofArgs | proven | changed | refused | shown | shownArgs | desc | text | format
  | stage | staged | stageOk | stageFailed | failStage
  | slice | windows | filterFn | filtered | populate | fillFn
  | mutable | handled | count | twice | capacity | dirty | iter | next | op
  | patch | output | slot | interval | reserved | indexed | copied | stop | limit
  | gaps | copies | cursor | item | segment | target | bounds | source | chunk | streamed | noted
  | fillArgs | refill | noSlack | skip | pairOfRanges | extend
  | closed | times | now | modified | timestamp | message | contextual
  | stamped | stampOk | stampFailed | failStamp | success
  deriving DecidableEq, Repr

def place (e : Env V) : String → Option V
  | "_1.path" => takeAs (e.lookup "_1") .image .path
  | "_1.file" => takeAs (e.lookup "_1") .image .file
  | "_1.map" => takeAs (e.lookup "_1") .image .map
  | "_1.arch" => takeAs (e.lookup "_1") .image .arch
  | "_1.exec_ranges" => takeAs (e.lookup "_1") .image .ranges
  | "_1.validated" => takeAs (e.lookup "_1") .image .validated
  | "_1.lld" => takeAs (e.lookup "_1") .image .lld
  | "_16.0" => takeAs (e.lookup "_16") .pair .operations
  | "_16.1" => takeAs (e.lookup "_16") .pair .buildId
  | "(_5 as variant core::option::Option::Some)._0" => takeAs (e.lookup "_5") .cache .location
  | "(_27 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_27") .staged .stageOk
  | "(_27 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_27") .staged .stageFailed
  | "(_92 as variant core::option::Option::Some)._0" => takeAs (e.lookup "_92") .next .op
  | "(_157 as variant core::option::Option::Some)._0" => takeAs (e.lookup "_157") .item .segment
  | "(_271 as variant core::option::Option::Some)._0" => takeAs (e.lookup "_271") .next .op
  | "(_364 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_364") .stamped .stampOk
  | "(_364 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_364") .stamped .stampFailed
  | "_2.0" => takeAs (e.lookup "_2") .fillArgs .mutable
  | "_2.1" => takeAs (e.lookup "_2") .fillArgs .stop
  | "_2.2" => takeAs (e.lookup "_2") .fillArgs .limit
  | s => e.lookup s

def arg (e : Env V) : Arg → Option V
  | .copy s _ | .move s _ => place e s
  | _ => none

def pack (ty : String) (id : Option Nat) (xs : List V) : Option V :=
  match id,xs with
  | some 0,[.unchanged] => some .clean
  | some 0,[.dirty] => some .success
  | some 1,[.changed] => some .refused
  | none,[.file] => some .proofArgs
  | none,[.shown] => some .shownArgs
  | none,[.mutable,.stop,.limit] => some .fillArgs
  | none,[.ranges,.arch,.lld] => do
    guard (ty.startsWith "bald_output_patch::{bald_output_patch::PatchImage<'a>}::commit::{closure#1}<")
    some .fillFn
  | none,[.path] => some .message
  | none,[] => if ty == "()" then some .skip else some .filterFn
  | _,_ => none

end LinkPatch.Mutation.Commit
