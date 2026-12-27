import Control_bald_output
import Control_bald_output_compare_policy

/-! Typed normal-flow projection of bald_output::write_inner starting
where the symbol and string sizes have been chosen. The opened file
is fresh, not reused, with no prepared mapping. Linux x86-64, headers
enabled, no streaming route or debug file, no sparse staging. Assume
normal drops, successful hash preparation and unwind_plan, and that
metadata-only helpers preserve the file. stored_ranges is nonempty
(the header range), and the other MapReturn contracts still apply.

Use scripts/aeneas-control.sh control_environment and frontend --ullbc
--dest "$out" -- --locked --no-default-features --lib -p bald-output
-p bald-output-compare-policy. In "$out" run control_program for each
package with these manifest lines:

    output +inner bald_output::write_inner
    output-compare-policy +compare bald_output_compare_policy::for_output
-/
namespace DriverMapSettled.Caller
open Aeneas.Control Aeneas.Control.Data Control_bald_output Control_bald_output_compare_policy

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def exitOf (p : Program) (pc : Nat) : Option Exit := (p[pc]?.join).map Block.exit

def comparison : Option Bool := do
  guard (data_fn_compare.row? 0 == some [⟨"_4", .use (.copy "_2" .bool)⟩])
  let .switch (.value "move _4") arms none ← exitOf fn_compare 0 | none
  let pc ← arms.lookup "false"
  let [⟨"_0", .use (.bool b)⟩] ← data_fn_compare.row? pc | none
  let .jump last ← exitOf fn_compare pc | none
  guard (data_fn_compare.row? last == some [] && exitOf fn_compare last == some .ret)
  return b

inductive Action where
  | settle | extend | map
  deriving Repr, DecidableEq

inductive Path where
  | attempt (op : Action) (ok err : Path)
  | propagated (op : Action)
  | ready
  deriving Repr, DecidableEq

/-- Keep the tuple components distinct from both incoming file handles
and computed lengths. Only recognized calls can supply these tokens. -/
inductive Value where
  | flag (b : Bool) | other | tx | path | pair | file | unprepared
  | endData | symBytes | strBytes | sym | str | last | symbols | alignment | width
  | names | plan | order | count | arch | total | usize | sections | sectionBytes
  | output (op : Action) | branch (op : Action) | residual (op : Action)
  | error (op : Action) | tuple | returned | prepared | current
  | skipped | transpose | noShrink | unwind | valid | unwindOk
  | stage | noDebug | noTail | ranges | stored | request | mapped | mapField
  deriving Repr, DecidableEq

abbrev Env := List (String × Value)

def read (e : Env) (x : String) : Value := (e.lookup x).getD .other

def arg (e : Env) : Arg → Value
  | .move x _ | .copy x _ => read e x
  | .bool b => .flag b
  | .int .u64 8 => .alignment
  | _ => .other

def call (name : String) (args : List Value) : Option Value :=
  match name, args with
  | "bald_arithmetic::align_up_pow2", [.endData, .alignment] => some .sym
  | "bald_layout_placement::sym_size", [.arch] => some .width
  | "bald_output_section_headers::{bald_output_section_headers::SectionNames}::headers",
      [.names, .last, .symbols, .flag false] => some .plan
  | "bald_output_section_headers::{bald_output_section_headers::SectionHeaderPlan<'_0>}::shoff", [.plan]
  | "bald_output_section_headers::{bald_output_section_headers::SectionHeaderPlan<'_0>}::count",
      [.plan, .count] => some .other
  | "alloc::vec::{alloc::vec::Vec<T>}::len", [.order] => some .count
  | "bald_output_section_headers::{bald_output_section_headers::SectionHeaderPlan<'_0>}::file_size",
      [.plan, .arch, .sym, .count] => some .total
  | "bald_output_compare_policy::for_output", [.usize, .flag false, _] => comparison.map Value.flag
  | "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref", [v] => some v
  | "bald_output_content_tables::input_hash::prepare", _ => some .other
  | "bald_output_record_copy::coverage::unwind_plan", [_, .flag false] => some .unwind
  | "core::option::{core::option::Option<T>}::is_some", [_] => some .other
  | "bald_output_oversized::settle", [.file, .unprepared, .flag false, .total, .pair] =>
      some (.output .settle)
  | "bald_execution::embedded", [] => some (.flag false)
  | "core::bool::{bool}::then", [.flag false, _] => some .skipped
  | "core::option::{core::option::Option<core::result::Result<T, E>>}::transpose", [.skipped] =>
      some .transpose
  | "core::option::{core::option::Option<T>}::is_none", [.noShrink] => some (.flag true)
  | "std::fs::{std::fs::File}::set_len", [.returned, .total] => some (.output .extend)
  | "bald_output_io::{bald_output_io::OutputTransaction}::staging", [.tx] => some .stage
  | "bald_output_stage::staging::{bald_output_stage::staging::Staging}::prefers_fresh_sparse",
      [.stage] => some (.flag false)
  | "core::option::{core::option::Option<T>}::filter", [.noDebug, _] => some .noDebug
  | "bald_memory_advice::output_folios_if", [_] => some .other
  | "bald_output_prepare::section_file_bytes", [.sections] => some .sectionBytes
  | "bald_output_prepare::stored_ranges", [.sections, .ranges] => some .stored
  | "bald_output_prepare::map_output", [_, .request] => some (.output .map)
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch", [v] =>
    match v with
    | .unwind => some .unwindOk
    | .transpose => some .valid
    | .output op => some (.branch op)
    | _ => none
  | "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for core::result::Result<T, F>}::from_residual",
      [.residual op] => some (.error op)
  | _, _ => none

def construct (name : String) (tag : Option Nat) (args : List Value) : Option Value :=
  match tag, args with
  | none, [.tx, .path] => some .pair
  | none, [.sym, .total] => some .ranges
  | some 0, [] => some .noTail
  | none, [.flag false, .path, .returned, .prepared, .total, .sym, .sectionBytes,
      .flag false, .flag false, .flag false, _, _, .stored, .noTail] => do
    guard (name.startsWith "bald_output_prepare::MapRequest<")
    return .request
  | _, _ => some .other

def reference (e : Env) (text : String) : Value :=
  if text.startsWith "&(*_12).sections." then read e (text.drop 1).toString
  else if text.startsWith "&(*_" then
    read e (String.ofList ((text.toList.drop 3).takeWhile (· != ')')))
  else if text.startsWith "&_" then read e (text.drop 1).toString
  else .other

/-- The only two length comparisons in this specialization have operands
current_len and file_size in that order. Supply the ordering computed
from the actual settle result and the header computation. -/
def rhs (ord : Ordering) (e : Env) : Rhs → Option Value
  | .use a => some (arg e a)
  | .other s => some (reference e s)
  | .not a => do
    let .flag b := arg e a | none
    return .flag (!b)
  | .cast .usize a => do guard (arg e a == .total); return .usize
  | .binary op x y =>
    match op, arg e x, arg e y with
    | .add _, .sym, .symBytes => some .str
    | .add _, .str, .strBytes => some .last
    | .div _, .symBytes, .width => some .symbols
    | .gt, .current, .total => some (.flag (ord == .gt))
    | .eq, .current, .total => some (.flag (ord == .eq))
    | _, _, _ => none
  | .construct name tag args => construct name tag (args.map (arg e))
  | .call name args => call name (args.map (arg e))
  | _ => none

def write (ord : Ordering) (e : Env) (w : Write) : Option Env := do
  let v ← rhs ord e w.value
  let x := w.place
  let fields := match v with
    | .tuple => [(x ++ ".0", Value.returned), (x ++ ".1", .prepared), (x ++ ".2", .current)]
    | .mapped => [(x ++ ".map", Value.mapField)]
    | _ => []
  return (x,v) :: (fields ++ e)

def start : Env := [
  ("_6", .tx), ("_9", .path), ("_19", .noDebug), ("_35", .flag false), ("_41", .names),
  ("_111", .file), ("_112", .flag false), ("_113", .unprepared),
  ("_123.0", .symBytes), ("_123.1", .strBytes),
  ("(*_12).image.file_data_end", .endData), ("(*_12).image.no_section_headers", .flag false),
  ("(*_12).target.arch", .arch), ("(*_12).sections.order", .order),
  ("(*_12).sections.outsecs", .sections)]

def field (s tag : String) := "(" ++ s ++ " as variant " ++ tag ++ ")._0"
def cont := "core::ops::control_flow::ControlFlow::Continue"
def stop := "core::ops::control_flow::ControlFlow::Break"

/-- Explore both Try outcomes for each fallible file operation. Only
accept error paths that propagate that residual to the real return.
The success observation is the caller's move from MappedOutput.map. -/
def walk (ord : Ordering) : Nat → Nat → Env → Option Path
  | 0, _, _ => none
  | fuel+1, pc, before => do
    let row ← data_fn_inner.row? pc
    let e ← row.foldlM (write ord) before
    if row.any (fun w => read e w.place == .mapField) then return .ready
    match ← exitOf fn_inner pc with
    | .ret => do
      let .error op := read e "_0" | none
      return .propagated op
    | .jump n => walk ord fuel n e
    | .switch (.value s) arms none => do
      guard (s.startsWith "move ")
      let .flag b := read e (s.drop 5).toString | none
      walk ord fuel (← arms.lookup (toString b)) e
    | .switch (.variant s) arms none => do
      match read e s with
      | .unwindOk => walk ord fuel (← arms.lookup cont) e
      | .valid => walk ord fuel (← arms.lookup cont) ((field s cont,.noShrink)::e)
      | .noDebug => walk ord fuel (← arms.lookup "core::option::Option::None") e
      | .branch op => do
        let value := match op with
          | .settle => Value.tuple
          | .extend => .other
          | .map => .mapped
        let success ← walk ord fuel (← arms.lookup cont) ((field s cont,value)::e)
        let failure ← walk ord fuel (← arms.lookup stop) ((field s stop,.residual op)::e)
        return .attempt op success failure
      | _ => none
    | _ => none

def project (ord : Ordering) : Option Path := do
  guard (data_fn_inner.row? 49 == some [
    ⟨"_111", .use (.move "_114.file" .other)⟩, ⟨"_112", .use (.copy "_114.reused" .bool)⟩,
    ⟨"_113", .use (.move "_114.prepared_map" .other)⟩])
  guard (at? data_fn_inner 0 "_19" == some (.use (.copy "_2.debug_file" .other)))
  walk ord 144 62 start

theorem fresh : project .lt = some
    (.attempt .settle (.attempt .extend (.attempt .map .ready (.propagated .map))
      (.propagated .extend)) (.propagated .settle)) := by
  decide +kernel

#print axioms fresh
end DriverMapSettled.Caller
