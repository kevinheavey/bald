import ControlProjection
import Control_bald_layout_assign_values

/-! Observe assignment through the mutable SymbolValue parameter,
the WeakUndef redirect, the value-producing calls and all writes of
the Rust Result. Local record construction is silent. The functions that
compute a value have proofs of their own: Aeneas translates callable_value,
anchor_value and anchor_word for GlobalValues. -/
open Aeneas.Control Aeneas.Control.Data Observe.Contract
open Control_bald_layout_assign_values
namespace GlobalEffects
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

inductive Input where
  | section | frame | common | linker | dynamic
  deriving DecidableEq, Repr

inductive Source where
  | zero | computed | absolute | linker | dynamic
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
  | .use (.move "_75" .other) => .set .computed
  | .use (.move "_115" .other) => .set .absolute
  | .use (.move "_256" .other) => .set .linker
  | .use (.move "_195" .other) => .set .dynamic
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
    some (if w.value == .use (.move "_157" .other) then .redirect else .invalid)
  | "_0" => some (response w.value)
  | "_39" => some (request .frame
      "bald_layout_assign_state::{bald_layout_assign_state::PreparedLayout<'_0>}::eh_frame_label" w.value)
  | "_50" => some (request .section "bald_layout_assign_symbols::section_sym_value" w.value)
  | "_102" => some (request .common (symbolValue ++ "resolved_value") w.value)
  | "_241" => some (request .linker (resolver ++ "linker_value") w.value)
  | "_190" => some (request .dynamic (resolver ++ "dynamic_value") w.value)
  | _ => none

def events : Events Event := fun _ ws => ws.filterMap watch

def blocks := chunks% fn_general

theorem whole : Observe.flatten blocks = fn_general := by rfl

def compiled := fromProgram fn_general data_fn_general events

end GlobalEffects
