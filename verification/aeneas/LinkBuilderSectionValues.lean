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
  | "(_91 as variant core::option::Option::Some)._0.0" => takeAs (e.lookup "_91") .next .index
  | "(_91 as variant core::option::Option::Some)._0.1" => takeAs (e.lookup "_91") .next .sec
  | "(_97 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_97") .present .windows
  | "(_97 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_97") .present .residual
  | "(_128 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_128") .checkedEdit .edit
  | "(_128 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_128") .checkedEdit .residual
  | "(_158 as variant core::ops::control_flow::ControlFlow::Continue)._0" =>
    takeAs (e.lookup "_158") .atFields .addresses
  | "(_158 as variant core::ops::control_flow::ControlFlow::Break)._0" =>
    takeAs (e.lookup "_158") .atFields .residual
  | "(*_9.flags)[copy _114]" => do
    guard (e.lookup "_9" = some .blob)
    takeAs (e.lookup "_114") .index .policy
  | "(*_116)" => takeAs (e.lookup "_116") .sizePtr .priorSize
  | "(*_120)" => takeAs (e.lookup "_120") .secPtr .priorHash
  | "(*_124)" => takeAs (e.lookup "_124") .windowPtr .priorWindow
  | "_157.section" => takeAs (e.lookup "_157") .addresses .sectionField
  | "_157.relocation_window" => takeAs (e.lookup "_157") .addresses .windowField
  | "(*_95).sechash" => takeAs (e.lookup "_95") .sec .newHash
  | "(*_95).winhash" => takeAs (e.lookup "_95") .sec .newWindow
  | "(*_95).body.len" => takeAs (e.lookup "_95") .sec .body
  | "(*(_192 as variant core::option::Option::Some)._0).0" => takeAs (e.lookup "_192") .job .base
  | "(*(_192 as variant core::option::Option::Some)._0).1" => takeAs (e.lookup "_192") .job .length
  | "(_127 as variant bald_input_cache_patch::Edit::Restore)._0" => takeAs (e.lookup "_127") .edit .change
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
  guard (p = "(*_284)" ∧ val = .yes)
  takeAs (e.lookup "_284") .patched .marked

end LinkPatch.Builder.Iteration
