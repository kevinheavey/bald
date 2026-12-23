import LinkMutationMachine

/-! Data dependencies of one iteration. In particular all seven
tables have the same section index, and source bytes, protected
intervals and cached destination stay paired all the way to push. -/
namespace LinkPatch.Builder.Iteration
open Mutation Aeneas.Control.Data

inductive V where
  | fp | blob | data | old | origin | output | drifted | flags | field | cursor | parallel
  | next | index | sec | step | present | windows | id | check | yes | no | width | advanced
  | policy | sizes | hashes | windowsHash | sizePtr | secPtr | windowPtr | priorSize | priorHash | priorWindow
  | previous | jobs | deletions | targets | sym | frames | compare | table | selection | checkedEdit | edit
  | residual | denied | drift | positions | atFields | addresses | sectionField | windowField
  | changedSec | changedWindow | placeSec | placeWindow | keepSec | keepWindow | secOff | winOff
  | job | newHash | newWindow | refresh | unplaced | base | length | change | cuts | body | len | differs
  | patched | marked | op | opSome | saveSec | saveWindow | secNote | winNote | row | pushed
  deriving DecidableEq

def place (e : Env V) : String → Option V
  | "(_97 as variant core::option::Option::Some)._0.0" => takeAs (e.lookup "_97") .next .index
  | "(_97 as variant core::option::Option::Some)._0.1" => takeAs (e.lookup "_97") .next .sec
  | "(_103 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_103") .present .windows
  | "(_103 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_103") .present .residual
  | "(_134 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_134") .checkedEdit .edit
  | "(_134 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_134") .checkedEdit .residual
  | "(_164 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_164") .atFields .addresses
  | "(_164 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_164") .atFields .residual
  | "(*_9.flags)[copy _120]" => do
    guard (e.lookup "_9" = some .blob)
    takeAs (e.lookup "_120") .index .policy
  | "(*_122)" => takeAs (e.lookup "_122") .sizePtr .priorSize
  | "(*_126)" => takeAs (e.lookup "_126") .secPtr .priorHash
  | "(*_130)" => takeAs (e.lookup "_130") .windowPtr .priorWindow
  | "_163.section" => takeAs (e.lookup "_163") .addresses .sectionField
  | "_163.relocation_window" => takeAs (e.lookup "_163") .addresses .windowField
  | "(*_101).sechash" => takeAs (e.lookup "_101") .sec .newHash
  | "(*_101).winhash" => takeAs (e.lookup "_101") .sec .newWindow
  | "(*_101).body.len" => takeAs (e.lookup "_101") .sec .body
  | "(*(_198 as variant core::option::Option::Some)._0).0" => takeAs (e.lookup "_198") .job .base
  | "(*(_198 as variant core::option::Option::Some)._0).1" => takeAs (e.lookup "_198") .job .length
  | "(_133 as variant bald_input_cache_patch::Edit::Restore)._0" => takeAs (e.lookup "_133") .edit .change
  | p => e.lookup p

def arg (e : Env V) : Arg → Option V
  | .copy p _ | .move p _ => place e p
  | .bool true => some .yes
  | .bool false => some .no
  | .int .usize 4 => some .width
  | _ => none

def reference (e : Env V) : String → Option V
  | "&_9.sizes" => takeAs (e.lookup "_9") .blob .sizes
  | "&_9.sechash" => takeAs (e.lookup "_9") .blob .hashes
  | "&_9.winhash" => takeAs (e.lookup "_9") .blob .windowsHash
  | "&_9.jobs" => takeAs (e.lookup "_9") .blob .jobs
  | "&_9.deletions" => takeAs (e.lookup "_9") .blob .deletions
  | "&_16.rela_target" => takeAs (e.lookup "_16") .fp .targets
  | "&_9.symtab_idx" => takeAs (e.lookup "_9") .blob .sym
  | "&_9.eh_shndx" => takeAs (e.lookup "_9") .blob .frames
  | s => do e.lookup (← borrowed s)

def store (e : Env V) (p : String) (val : V) : Option V := do
  guard (p = "(*_290)" ∧ val = .yes)
  takeAs (e.lookup "_290") .patched .marked

end LinkPatch.Builder.Iteration
