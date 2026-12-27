import DriverNoDynamicInfoShape
import Control_bald_layout_build_options
import Control_bald_output

namespace LinkReference.Equivalence.DriverNoDynamicInfo
open Aeneas.Control Data Boolean Control_bald_layout_build_options Control_bald_output
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def optionCall := "core::option::{core::option::Option<T>}::is_some"

def forceTree := project bool_fn_dynamicOptions {
  entry := 3
  inputs := [("(*_1).dynamic.lld_exports", .input "lld"),
    ("(*_1).dynamic.export_dynamic", .input "export")]
  external := fun _ w => match w.value with
    | .call "core::str::{str}::is_empty" [.move "_54" .other] => some (.input "empty")
    | .call "core::option::{core::option::Option<T>}::is_some" [.move "_56" .other] =>
      some (.input "list")
    | _ => none
  stop := fun pc => if pc == 13 then some (.place "_51") else none }

def loaderTree := project bool_fn_loader {
  inputs := [("(*_1).image.pie", .input "pie"), ("(*_1).image.shared", .input "shared"),
    ("(*_1).dynamic.interp_given", .input "given")]
  external := fun _ w => match w.value with
    | .call "core::str::{str}::is_empty" [.move "_6" .other] => some (.input "empty")
    | _ => none }

def writerTree := project bool_fn_sections {
  external := fun _ w => match w.value with
    | .call name [.move src .other] => if name != optionCall then none else
        match src with
        | "_7" => some (.input "info")
        | "_9" => some (.input "ifunc")
        | "_10" => some (.input "interp")
        | _ => none
    | _ => none
  stop := fun pc => if pc == 9 then some (.place "_5") else none }

theorem flags (e : String → Bool) :
    observed forceTree e = some (!e "lld" && e "empty" && (e "export" || e "list")) ∧
    observed loaderTree e = some (e "pie" && !e "shared" && e "given" && !e "empty") := by
  have f : forceTree = some (test "lld" (.const false) (test "empty"
      (test "export" (.const true) (.input "list")) (.const false))) := by decide +kernel
  have l : loaderTree = some (test "pie" (test "shared" (.const false)
      (test "given" (.neg (.input "empty")) (.const false))) (.const false)) := by decide +kernel
  simp only [observed,f,l,test,branch,Option.map_some]
  simp only [Expr.eval]
  constructor
  · cases e "lld" <;> cases e "empty" <;> cases e "export" <;> cases e "list" <;> rfl
  · cases e "pie" <;> cases e "shared" <;> cases e "given" <;> cases e "empty" <;> rfl

theorem writer (e : String → Bool) :
    observed writerTree e = some (e "info" || e "ifunc" || e "interp") := by
  have w : writerTree = some (test "info" (.const true)
      (test "ifunc" (.const true) (.input "interp"))) := by decide +kernel
  simp only [observed,w,test,branch,Option.map_some]
  simp only [Expr.eval]
  cases e "info" <;> cases e "ifunc" <;> rfl

def field (t : Table) (pc : Nat) (dst : String) (i : Nat) : Option Arg := do
  let .construct _ none fields ← at? t pc dst | none
  fields[i]?

theorem operands :
    at? data_fn_dynamicOptions 4 "_54" =
      some (.other "&(*(*_1).dynamic.interp) with_metadata(read (*_1).dynamic.interp.metadata)") ∧
    at? data_fn_dynamicOptions 8 "_56" = some (.other "&(*_1).symbols.dynamic_list") ∧
    at? data_fn_dynamicOptions 13 "_61" =
      some (.call "bald_layout_build_options::pie_loader" [.move "_62" .other]) ∧
    field data_fn_dynamicOptions 42 "_48" 1 = some (.move "_51" .bool) ∧
    field data_fn_dynamicOptions 42 "_48" 6 = some (.move "_61" .bool) ∧
    at? data_fn_sections 0 "_7" = some (.other "&(*(*_1)._0).dynamic.info") ∧
    at? data_fn_sections 3 "_9" = some (.other "&(*(*_1)._0).synthetic.ifunc_sections") ∧
    at? data_fn_sections 7 "_10" = some (.other "&(*(*_1)._0).synthetic.interp_phdr") := by
  decide +kernel

#print axioms flags
#print axioms writer
#print axioms operands
end LinkReference.Equivalence.DriverNoDynamicInfo
