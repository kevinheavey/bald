import Aeneas.Control.Boolean
import Control_bald_layout_assign
import Control_bald_layout_assign_symbols
import Operands

/-! Recover the record flags from prepare_globals and the two
short-circuit decisions in assign_addresses. The Boolean graph
interprets both arms of each switch. External tests are bound to
their typed operands, including each distinct option being tested. -/
open Aeneas.Control.Boolean Aeneas.Control.Data
open Control_bald_layout_assign Control_bald_layout_assign_symbols
namespace GlobalRecords.Mode
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def fields (layout : Layout) (pc : Nat) (var : String) (t : Table)
    (slots : List (Nat × String × Arg)) : Bool :=
  match at? t pc var with
  | some (.construct name none args) =>
    (name == layout.name || name.startsWith (layout.name ++ "<")) &&
    args.length == layout.fields.length &&
    slots.all fun (i,label,value) =>
      (layout.fields[i]?.map Prod.fst == some label) && args[i]? == some value
  | _ => false

def request (caller prepare : Table) : Bool :=
  Observe.writes caller [
    (0,"_8",.use (.copy "_2.options" .other)),
    (0,"_11",.use (.copy "_2.incremental_recording" .bool)),
    (160,"_301",.use (.copy "_8.strip_all" .bool)),
    (160,"_302",.use (.copy "_8.sections.emit_relocs" .bool)),
    (165,"_325",.use (.copy "_11" .bool)),
    (192,"_265",.call "bald_layout_assign_symbols::prep::prepare_globals" [.move "_266" .other])] &&
  fields layout_request 192 "_266" caller [
    (10,"strip_all",.move "_301" .bool),(11,"emit_relocs",.move "_302" .bool),
    (21,"incremental_recording",.move "_325" .bool)] &&
  Observe.writes prepare [
    (0,"_12",.use (.copy "_1.strip_all" .bool)),
    (0,"_13",.use (.copy "_1.emit_relocs" .bool)),
    (0,"_23",.use (.copy "_1.incremental_recording" .bool)),
    (303,"_633",.use (.copy "_541" .bool)),
    (303,"_634",.use (.copy "_543" .bool))] &&
  fields layout_prep 353 "_0" prepare [
    (11,"emit_symtab",.move "_633" .bool),(12,"record_origins",.move "_634" .bool)]

private def stop (pc : Nat) (name : String) (atPC : Nat) : Option Output :=
  if atPC == pc then some (.place name) else none

def prep (g : Graph) (place : String) :=
  project g {
    entry := 261, stop := stop 267 place
    inputs := [("_12",.input "strip"),("_13",.input "relocs"),("_23",.input "incremental")] }

private def external (pc : Nat) (w : Write) : Option Expr :=
  match pc,w.place with
  | 281,"_541" => some (.input "riscv")
  | 284,"_540" => some (.input "loongarch")
  | 288,"_547" => some (.input "noScript")
  | 290,"_549" => some (.input "noVersionScript")
  | 292,"_544" => some (.input "noDynamic")
  | 303,"_557" => some (.input "large")
  | 306,"_560" => some (.input "moving")
  | 315,"_564" => some (.input "enough")
  | _,_ => none

private def absent (name : String) :=
  Rhs.call "core::option::{core::option::Option<T>}::is_none" [.move name .other]

def vectorLength (name : String) :=
  Rhs.call "alloc::vec::{alloc::vec::Vec<T>}::len" [.move name .other]

def tests (t : Table) :=
  Observe.writes t [
    (0,"_9",.use (.move "_2.deletions" .other)),
    (0,"_13",.use (.copy "_8.sections.image" .other)),
    (0,"_14",.use (.copy "_8.sections.target" .other)),
    (8,"_23",.use (.move "_26.layout" .other)),
    (281,"_542",.use (.copy "(*_14).arch" .other)),
    (281,"_541",.call "bald_elf_types::{bald_elf_types::Arch}::is_riscv" [.move "_542" .other]),
    (284,"_543",.use (.copy "(*_14).arch" .other)),
    (284,"_540",.call "bald_elf_types::{bald_elf_types::Arch}::is_loongarch" [.move "_543" .other]),
    (288,"_548",.other "&_8.sections.script"),(288,"_547",absent "_548"),
    (290,"_550",.other "&_8.version_script"),(290,"_549",absent "_550"),
    (292,"_551",.other "&_23.dyn_info"),(292,"_544",absent "_551"),
    (302,"_559",.other "&(*_3).globals"),(302,"_558",vectorLength "_559"),
    (303,"_557",.call "bald_performance_policy::symbols::{bald_performance_policy::symbols::SymbolPolicy}::fast_global_records"
      [.read "bald_performance_policy::symbols::PRODUCTION" .other,.move "_558" .usize]),
    (306,"_561",.other "&_9"),
    (306,"_560",.call "bald_layout_placement::{bald_layout_placement::Deletions}::moves_symbols"
      [.move "_561" .other])]

def relaxing (g : Graph) := project g { entry := 281, stop := stop 286 "_540", external }

def plain (g : Graph) := project g {
    entry := 286, stop := stop 297 "_544", external
    inputs := [("(*_13).shared",.input "shared"),("(*_13).pie",.input "pie")] }

def fast (g : Graph) := project g {
    entry := 297, stop := stop 312 "_552", external
    inputs := [("_265.11",.input "emit"),("_265.12",.input "origins"),
      ("_540",.input "relax"),("_544",.input "plain")] }

private def choose (emit fast quiet : Bool) (pc : Nat) : Option Output :=
  match pc with
  | 338 => some (.value fast)
  | 360 => some (.value emit)
  | 384 => some (.value quiet)
  | _ => none

def dispatch (g : Graph) (general direct quiet : Bool) := project g {
  entry := 336, stop := choose general direct quiet
  inputs := [("_265.11",.input "emit"),("_552",.input "fast")] }

def originFlag : Expr :=
  .branch (.neg (.input "strip")) (.branch (.input "incremental") (.const true) (.input "relocs")) (.const false)

def emitFlag : Expr :=
  let x := Expr.neg (.input "strip")
  .branch x (.branch (.input "incremental") x x) x

def relaxed : Expr := .branch (.input "riscv") (.const true) (.input "loongarch")

def staticRecords : Expr :=
  .branch (.input "shared") (.const false) (.branch (.input "pie") (.const false)
    (.branch (.input "noScript") (.branch (.input "noVersionScript") (.input "noDynamic") (.const false))
      (.const false)))

def directRecords : Expr :=
  let allowed := Expr.neg (.input "moving")
  .branch (.input "emit") (.branch (.input "origins") (.const false)
    (.branch (.input "relax") (.const true) (.branch (.input "plain") allowed
      (.branch (.input "large") allowed (.const false))))) (.const false)

def routed (general direct quiet : Bool) : Expr :=
  .branch (.input "emit") (.branch (.input "fast") (.const direct) (.const general)) (.const quiet)

theorem prepared : request data_fn_assign data_fn_prepare = true := by decide +kernel
theorem identified : tests data_fn_assign = true := by decide +kernel
theorem emit_eq : prep bool_fn_prepare "_541" = some emitFlag := by decide +kernel
theorem origins_eq : prep bool_fn_prepare "_543" = some originFlag := by decide +kernel
theorem relax_eq : relaxing bool_fn_assign = some relaxed := by decide +kernel
theorem static_eq : plain bool_fn_assign = some staticRecords := by decide +kernel
theorem direct_eq : fast bool_fn_assign = some directRecords := by decide +kernel
theorem fast_route : dispatch bool_fn_assign false true false = some (routed false true false) := by decide +kernel
theorem general_route : dispatch bool_fn_assign true false false = some (routed true false false) := by decide +kernel
theorem quiet_route : dispatch bool_fn_assign false false true = some (routed false false true) := by decide +kernel

end GlobalRecords.Mode
