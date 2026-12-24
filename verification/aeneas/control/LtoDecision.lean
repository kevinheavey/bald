import Aeneas.Control.Branches
import Control_bald_lto_abi
import Control_bald_lto_resolution
import DynLtoMir

/-! Extract the decisions between joins of resolve_one. The inputs name the
results of lookups, comparisons and field reads. Each split below checks
the compiler operand. Return codes come from the compiled ABI constants.
The standalone proof supplies the answers at the cuts between regions. -/
namespace LtoDecision

open Aeneas.Control Aeneas.Control.Data Aeneas.Control.Branches
open Control_bald_lto_abi Control_bald_lto_resolution Relr.Dynamic.Lto

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def number (t : Table) : Option Nat := do
  let .use (.int .i32 (.ofNat n)) ← Data.at? t 0 "_0" | none
  return n

private def abi : String → Option Nat
  | "bald_lto_abi::LDPR_UNDEF" => number data_fn_undef
  | "bald_lto_abi::LDPR_PREEMPTED_REG" => number data_fn_preReg
  | "bald_lto_abi::LDPR_PREEMPTED_IR" => number data_fn_preIR
  | "bald_lto_abi::LDPR_RESOLVED_EXEC" => number data_fn_native
  | "bald_lto_abi::LDPR_RESOLVED_DYN" => number data_fn_dynamic
  | "bald_lto_abi::LDPR_RESOLVED_IR" => number data_fn_ir
  | "bald_lto_abi::LDPR_PREVAILING_DEF" => number data_fn_winner
  | "bald_lto_abi::LDPR_PREVAILING_DEF_IRONLY" => number data_fn_localIR
  | "bald_lto_abi::LDPR_PREVAILING_DEF_IRONLY_EXP" => number data_fn_exportIR
  | _ => none

inductive Query where
  | flag (name : String)
  | test (name : String) (tag : Nat)
  deriving DecidableEq, Repr

inductive Answer where
  | code (n : Nat)
  | bit (b : Bool)
  | input (name : String)
  deriving DecidableEq, Repr

abbrev Flags := String → Bool
abbrev Tags := String → Nat

def ask (b : Flags) (n : Tags) : Query → Bool
  | .flag k => b k
  | .test k v => n k == v

def code (n : Tags) : Answer → Option Nat
  | .code x => some x
  | .input k => some (n k)
  | _ => none

def bit (b : Flags) : Answer → Option Bool
  | .bit x => some x
  | .input k => some (b k)
  | _ => none

private def read (pc : Nat) (w : Write) : Option Answer := do
  match w.value with
  | .use (.read name .i32) => return .code (← abi name)
  | .use (.bool b) => return .bit b
  | .use (.copy "_10" .bool) => guard (pc == 17); return .input "fallback"
  | .call "core::option::{core::option::Option<T>}::unwrap_or" [.move "_23" _, .move "_29" .bool] =>
      guard (pc == 14)
      return .input "owner"
  | .call "core::option::{core::option::Option<T>}::is_none_or" [.move "_94" _, .move "_95" _] =>
      guard (pc == 89)
      return .input "scripted"
  | _ => none

/-- Repeated reads of the same flag have a single interpretation. -/
private def flag : String → Option String
  | "move _11" => some "defined"
  | "move _12" => some "comdat"
  | "move _20" | "move _41" | "move _98" | "move _102" | "move _114"
  | "move _124" | "move _131" | "move _148" => some "lld"
  | "move _21" | "move _149" => some "common"
  | "move _42" => some "reference"
  | "move _43" => some "rawChanged"
  | "move _46" => some "absolute"
  | "move _51" => some "strong"
  | "move _53" => some "changed"
  | "move _63" | "move _111" => some "native"
  | "move _66" | "move _175" | "move _116" => some "dynamic"
  | "move _58" | "move _139" => some "foreign"
  | "move _171" => some "probe"
  | "move _174" | "move _178" | "move _71" => some "gcc"
  | "move _76" => some "same"
  | "move _86" => some "excluded"
  | "move _87" => some "hidden"
  | "move _97" | "move _125" => some "preserve"
  | "move _99" => some "nativeRef"
  | "move _103" | "move _115" | "move _126" => some "visible"
  | "move _104" => some "sharedLater"
  | "move _119" | "move _132" => some "listed"
  | "move _127" => some "rawDynamic"
  | "move _130" => some "exportAll"
  | "move _151" => some "different"
  | "move _160" => some "versioned"
  | _ => none

private def byte : String → Option Nat
  | "0u8" => some 0
  | "1u8" => some 1
  | "2u8" => some 2
  | "3u8" => some 3
  | "4u8" => some 4
  | _ => none

private def splitOn (_ : Nat) (t : Test) (keys : List String) : Option (Split Query Answer) := do
  match t with
  | .value "copy (*_1).kind" => return .multi ((← keys.mapM byte).map (.test "kind"))
  | .value "copy _88" => return .multi ((← keys.mapM byte).map (.test "visibility"))
  | .value p => return .binary (.flag (← flag p))
  | .variant "_33" =>
    guard (keys == ["core::option::Option::None","core::option::Option::Some"])
    return .multi [.test "present" 0, .test "present" 1] (some (.code 0))
  | .variant "(_33 as variant core::option::Option::Some)._0" =>
    guard (keys == ["bald_lto_resolution::Winner::Native","bald_lto_resolution::Winner::Dynamic",
      "bald_lto_resolution::Winner::Ir"])
    return .multi [.test "tag" 0, .test "tag" 1, .test "tag" 2] (some (.code 0))
  | _ => none

abbrev Part := Region Query Answer

private def untilJoin (start finish : Nat) (place : String) : Part where
  entry := start
  result := place
  write := read
  split := splitOn
  stop pc := if pc == finish then some .result else none

private def outcome (start : Nat) (cuts : List (Nat × Answer) := []) : Part where
  entry := start
  write := read
  split := splitOn
  stop pc := (cuts.lookup pc).map .value

def defined := untilJoin 0 3 "_11"
def lost := outcome 3 [(8,.code 0)]
def exclude := untilJoin 8 18 "_19"
def script := outcome 18 [(23,.input "refGate"),(36,.code 0)]
def reference := untilJoin 23 26 "_42"
def overrideRef := outcome 26 [(36,.code 0)]
def route := outcome 36 [(37,.input "reference"),(58,.input "definition")]
def routeRef := outcome 37 [(38,.input "absent"),(54,.input "ir")]
def noRef := outcome 38
def irRef := outcome 54
def routeDef := outcome 58 [(59,.input "absent"),(73,.input "native"),(77,.input "ir")]
def noDef := outcome 59
def nativeDef := outcome 73
def irDef := outcome 77 [(79,.input "won"),(132,.input "lostIR")]
def hidden := untilJoin 83 86 "_87"
def exportStart : Part := { untilJoin 79 91 "_85" with
  stop pc := match pc with
    | 83 => some (.value (.input "visibilityGate"))
    | 91 => some .result
    | _ => none }
def exportEnd := untilJoin 86 91 "_85"
def prevail := outcome 91 [(116,.input "rest")]
def exports := outcome 116
def otherIR := outcome 132

def recover (p : Program) (part : Part) :=
  project p data_fn_resolve part 48

private def results (f : Answer → Option α) : Tree Query Answer → Option (Tree Query α)
  | .leaf x => return .leaf (← f x)
  | .branch q y z => return .branch q (← results f y) (← results f z)

def decision (r : Part) (b : Flags) (n : Tags) :=
  (recover fn_resolve r).bind (results (code n)) |>.map (Tree.eval (ask b n) id)

def predicate (r : Part) (b : Flags) (n : Tags) :=
  (recover fn_resolve r).bind (results (bit b)) |>.map (Tree.eval (ask b n) id)

theorem defined_eq (b : Flags) (n : Tags) :
    predicate defined b n = some (Mir.defined (n "kind")) := by
  rfl

theorem lost_eq (b : Flags) (n : Tags) :
    decision lost b n = some (Mir.lost (b "defined") (b "comdat")) := by
  rfl

theorem exclude_eq (b : Flags) (n : Tags) :
    predicate exclude b n =
      some (Mir.exclude (b "lld") (b "common") (b "owner") (b "fallback")) := by rfl

theorem reference_eq (b : Flags) (n : Tags) :
    predicate reference b n = some (Mir.reference (n "kind")) := by rfl

theorem script_eq (b : Flags) (n : Tags) :
    decision script b n = some (Mir.script (n "refGate") (b "lld")) := by rfl

theorem overrideRef_eq (b : Flags) (n : Tags) :
    decision overrideRef b n =
      some (Mir.overrideRef (b "reference") (b "rawChanged") (b "absolute")) := by rfl

theorem route_eq (b : Flags) (n : Tags) :
    decision route b n =
      some (Mir.route (n "kind") (n "definition") (n "reference")) := by rfl

theorem routeRef_eq (b : Flags) (n : Tags) :
    decision routeRef b n =
      some (Mir.routeRef (n "present") (n "tag") (n "absent") (n "ir")) := by rfl

theorem routeDef_eq (b : Flags) (n : Tags) :
    decision routeDef b n =
      some (Mir.routeDef (n "present") (n "tag") (n "absent") (n "ir") (n "native")) := by rfl

theorem noRef_eq (b : Flags) (n : Tags) :
    decision noRef b n = some (Mir.noRef (b "strong") (b "changed") (b "native") (b "dynamic")) := by rfl

theorem irRef_eq (b : Flags) (n : Tags) :
    decision irRef b n = some (Mir.irRef (b "foreign")) := by rfl

theorem nativeDef_eq (b : Flags) (n : Tags) :
    decision nativeDef b n = some (Mir.nativeDef (b "gcc")) := by rfl

theorem irDef_eq (b : Flags) (n : Tags) :
    decision irDef b n = some (Mir.irDef (n "won") (n "lostIR") (b "same")) := by rfl

theorem hidden_eq (b : Flags) (n : Tags) :
    predicate hidden b n = some (Mir.hidden (n "visibility")) := by rfl

/-- Split at the visibility subquery. Both paths that reject an export
    must reach the store of false. -/
theorem exportable_eq (b : Flags) (n : Tags) :
    (predicate exportEnd b n >>= fun pass =>
      predicate exportStart (fun k => if k == "visibilityGate" then pass else b k) n) =
      some (Mir.exportable (b "excluded") (b "hidden") (b "scripted")) := by rfl

theorem prevail_eq (b : Flags) (n : Tags) :
    decision prevail b n = some (Mir.prevail (n "rest") (b "lld") (b "preserve")
      (b "nativeRef") (b "visible") (b "sharedLater") (b "native") (b "dynamic") (b "listed")) := by
  rfl

theorem exports_eq (b : Flags) (n : Tags) :
    decision exports b n = some (Mir.exports (b "lld") (b "preserve") (b "visible")
      (b "rawDynamic") (b "exportAll") (b "listed")) := by rfl

theorem otherIR_eq (b : Flags) (n : Tags) :
    decision otherIR b n = some (Mir.otherIR (b "foreign") (b "lld") (b "common")
      (b "different") (b "versioned")) := by rfl

theorem noDef_eq (b : Flags) (n : Tags) :
    decision noDef b n = some (Mir.noDef (b "probe") (b "gcc") (b "dynamic")) := by rfl

#print axioms defined_eq
#print axioms lost_eq
#print axioms exclude_eq
#print axioms reference_eq
#print axioms script_eq
#print axioms overrideRef_eq
#print axioms route_eq
#print axioms routeRef_eq
#print axioms routeDef_eq
#print axioms noRef_eq
#print axioms irRef_eq
#print axioms nativeDef_eq
#print axioms irDef_eq
#print axioms hidden_eq
#print axioms exportable_eq
#print axioms prevail_eq
#print axioms exports_eq
#print axioms otherIR_eq
#print axioms noDef_eq
end LtoDecision
