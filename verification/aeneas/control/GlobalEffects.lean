import ControlProjection
import Control_bald_layout_assign_values

/-! Observe assignment through the mutable SymbolValue parameter,
the WeakUndef redirect, the value-producing calls and all writes of
the Rust Result. Local record construction is silent. -/
open Aeneas.Control Aeneas.Control.Data Observe.Contract
open Control_bald_layout_assign_values
namespace GlobalEffects
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

inductive Input where
  | section | frame | stub | common | linker | plt
  deriving DecidableEq, Repr

inductive Source where
  | zero | computed | stub | absolute | linker | plt | copy
  deriving DecidableEq, Repr

inductive Event where
  | read (input : Input)
  | set (source : Source)
  | redirect | recur | success | error | invalid
  deriving DecidableEq, Repr

def symbolValue := "bald_input_types::{bald_input_types::SymbolValue}::"
def resolver := "bald_layout_assign_values::{bald_layout_assign_values::GlobalResolveContext<'a, 'link>}::"
def preparation := "bald_layout_assign_symbols::prep::{bald_layout_assign_symbols::prep::GlobalPrep}::"

private def store : Rhs → Event
  | .use (.read key .other) => if key == symbolValue ++ "ZERO" then .set .zero else .invalid
  | .use (.move "_80" .other) => .set .computed
  | .use (.move "_90" .other) => .set .stub
  | .use (.move "_237" .other) => .set .absolute
  | .use (.move "_796" .other) => .set .linker
  | .use (.move "_477" .other) => .set .plt
  | .use (.move "_488" .other) => .set .copy
  | _ => .invalid

private def response : Rhs → Event
  | .construct _ (some 0) [_] => .success
  | .construct _ (some 1) [_] => .error
  | .call name _ =>
    let residual := "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> " ++
      "for core::result::Result<T, F>}::from_residual"
    if name == residual then .error
    else if name == resolver ++ "resolve_general" then .recur else .invalid
  | _ => .invalid

private def request (src : Input) (fn : String) : Rhs → Event
  | .call name _ => if name == fn then .read src else .invalid
  | _ => .invalid

def watch (w : Write) : Option Event :=
  match w.place with
  | "(*_5)" => some (store w.value)
  | "(*_4).2" =>
    some (if w.value == .use (.move "_292" .other) then .redirect else .invalid)
  | "_0" => some (response w.value)
  | "_44" => some (request .frame
      "bald_layout_assign_state::{bald_layout_assign_state::PreparedLayout<'_0>}::eh_frame_label" w.value)
  | "_55" => some (request .section "bald_layout_assign_symbols::section_sym_value" w.value)
  | "_91" => some (request .stub (preparation ++ "ifunc_address") w.value)
  | "_223" => some (request .common (symbolValue ++ "resolved_value") w.value)
  | "_624" => some (request .linker (resolver ++ "linker_value") w.value)
  | "_442" => some (request .plt "bald_layout_types::{bald_layout_types::DynInfo}::plt_addr" w.value)
  | _ => none

def events : Events Event := fun _ ws => ws.filterMap watch

def blocks := chunks% fn_general

theorem whole : Observe.flatten blocks = fn_general := by rfl

def compiled := fromProgram fn_general data_fn_general events

end GlobalEffects
