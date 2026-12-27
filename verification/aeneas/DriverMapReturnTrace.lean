import DriverMapReturnPrefix
import DriverMapReturnWorker

/-! Typed normal-flow continuation after MmapMut::map_mut. The OS can
fail or return any slice length. Specialize to Linux, non-embedded,
non-streaming, no large folios, tail=None, stored nonempty. As for the
prefix, drops and library calls do not unwind. The two iterator chains
over range metadata terminate and their allocations succeed. Their
results are consumed by then_some even when it discards the plan.
Neither chain receives the mapping. -/
namespace DriverMapReturn
open Aeneas.Control Aeneas.Control.Data Control_bald_output_prepare DriverMapExtract
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

inductive Outcome where
  | invalid | osError | tooShort | ok (worker prepared : Bool)
  deriving Repr, DecidableEq

/-- The only remaining symbolic tests are Try::branch on the OS result
and the strict comparison of the returned slice length with mapped_len. -/
inductive Trace where
  | os (success failure : Trace)
  | short (yes no : Trace)
  | ret (result : Outcome)
  deriving Repr, DecidableEq

inductive Local where
  | file | total | mapped | content | noTail | stored | flag (b : Bool)
  | osResult | context | branch | map | residual | slice | capacity | short
  | metadata | plan | noPlan | wrapper (worker : Bool)
  | output (worker prepared : Bool) | internal | result (r : Outcome)
  deriving Repr, DecidableEq

abbrev Locals := List (String × Local)

/-- The locals checked by resume plus the three additional input fields
checked by fields. POPULATE_AVAILABLE is cfg!(target_os = "linux"). -/
def locals : Locals := [
  ("_5", .file), ("_7", .total), ("_11", .flag false), ("_12", .flag false),
  ("_17", .stored), ("_18", .noTail), ("_19", .mapped), ("_28", .content),
  ("_63", .flag false), ("_68", .flag false), ("_121", .osResult),
  ("bald_output_prepare::POPULATE_AVAILABLE", .flag true),
  ("bald_output_policy::output::PRODUCTION", .metadata)]

private def arg (e : Locals) : Arg → Option Local
  | .move s _ | .copy s _ | .read s _ => e.lookup s
  | .bool b => some (.flag b)
  | _ => none

private def invoke (populate : Bool) (name : String) (args : List Local) : Option Local :=
  match name, args with
  | "anyhow::context::{impl anyhow::Context<T, E> for core::result::Result<T, E>}::with_context",
      [.osResult, .metadata] => some .context
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",
      [.context] => some .branch
  | "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual",
      [.residual] => some (.result .osError)
  | "memmap2::{impl core::ops::deref::Deref<[u8]> for memmap2::MmapMut}::deref",
      [.map] => some .slice
  | "core::slice::{[T]}::len", [.slice] => some .capacity
  | "bald_error::internal", [.metadata] => some .internal
  | "bald_large_folio_output::large_folios", [.file] => some (.flag false)
  | "bald_execution::embedded", [] => some (.flag false)
  | "bald_output_policy::output::{bald_output_policy::output::OutputPolicy}::populate_output",
      [.metadata, .total, .flag false] => some (.flag populate)
  | "core::slice::{[T]}::is_empty", [.stored] => some (.flag false)
  | "core::slice::{[T]}::iter", [.stored]
  | "core::option::{core::option::Option<T>}::iter", [.metadata]
  | "core::iter::traits::iterator::Iterator::map", [.metadata, .metadata]
  | "core::iter::traits::iterator::Iterator::filter", [.metadata, .metadata]
  | "core::iter::traits::iterator::Iterator::collect", [.metadata]
  | "core::iter::traits::iterator::Iterator::flatten", [.metadata]
  | "core::iter::traits::iterator::Iterator::copied", [.metadata] => some .metadata
  | "core::bool::{bool}::then_some", [.flag false, .plan] => some .noPlan
  | "bald_output_populate_write::{bald_output_populate_write::PopulatingMap}::new",
      [.map, .mapped, .noPlan] => newWithoutPlan.map Local.wrapper
  | _, _ => none

private def evalWrite (populate : Bool) (e : Locals) : Rhs → Option Local
  | .use a => arg e a
  | .call name args => do invoke populate name (← args.mapM (arg e))
  | .other "&_117" => e.lookup "_117"
  | .other "&(*_131) with_metadata(read _131.metadata)" => e.lookup "_131"
  | .other "&(*_5)" => e.lookup "_5"
  | .other "&(*_17) with_metadata(read _17.metadata)" => e.lookup "_17"
  | .other "&(*_4) with_metadata(read _4.metadata)" | .other "&_19" | .other "&_41"
  | .other "&bald_output_prepare::map_output::{promoted_const#2} with_metadata(const 72usize)" =>
      some .metadata
  | .binary .lt (.move a .usize) (.move b .usize) => do
      guard (e.lookup a == some .capacity && e.lookup b == some .mapped)
      return .short
  | .construct name tag args => do
      match name, tag, ← args.mapM (arg e) with
      | "core::result::Result<bald_output_prepare::MappedOutput, anyhow::Error>", some 1,
          [.internal] => return .result .tooShort
      | "core::result::Result<bald_output_prepare::MappedOutput, anyhow::Error>", some 0,
          [.output w p] => return .result (.ok w p)
      | "bald_output_prepare::MappedOutput", none, [.wrapper w, .flag p] => return .output w p
      | "bald_output_populate_write::Plan", some 1, [.content, .metadata, .metadata] => return .plan
      | n, none, xs => do
        guard (n.startsWith "bald_output_prepare::map_output::{closure#" && xs.all (· == .metadata))
        return .metadata
      | _, _, _ => none
  | _ => none

private def step (populate : Bool) (e : Locals) (w : Write) : Option Locals := do
  let x ← evalWrite populate e w.value
  return (w.place,x) :: e

def follow (populate : Bool) : Nat → Nat → Locals → Option Trace
  | 0, _, _ => none
  | fuel+1, pc, before => do
    let row ← data_fn_mapOutput.row? pc
    let e ← row.foldlM (step populate) before
    match ← exitAt pc with
    | .jump n => follow populate fuel n e
    | .ret => do
      let some (.result result) := e.lookup "_0" | none
      return .ret result
    | .switch (.value s) cs fb => do
      guard (s.startsWith "move ")
      let yes ← arm cs fb "true"
      let no ← arm cs fb "false"
      match ← e.lookup (s.drop 5).toString with
      | .flag b => follow populate fuel (if b then yes else no) e
      | .short => return .short (← follow populate fuel yes e) (← follow populate fuel no e)
      | _ => none
    | .switch (.variant s) cs fb => do
      match ← e.lookup s with
      | .noTail => follow populate fuel (← arm cs fb "core::option::Option::None") e
      | .branch => do
        let cont := "core::ops::control_flow::ControlFlow::Continue"
        let stop := "core::ops::control_flow::ControlFlow::Break"
        let field := fun v => "(" ++ s ++ " as variant " ++ v ++ ")._0"
        let success ← follow populate fuel (← arm cs fb cont) ((field cont,.map)::e)
        let failure ← follow populate fuel (← arm cs fb stop) ((field stop,.residual)::e)
        return .os success failure
      | _ => none
    | _ => none

theorem returned : follow false 80 111 locals =
    some (.os (.short (.ret .tooShort) (.ret (.ok false false))) (.ret .osError)) := by
  decide +kernel

#print axioms returned
end DriverMapReturn
