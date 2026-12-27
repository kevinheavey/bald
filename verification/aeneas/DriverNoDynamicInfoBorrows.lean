import DriverNoDynamicInfoProjection

/-! Additional checks on the intervals between the observed moves.
Missing rows are unwind holes. This checks direct writes to a whole
local, separately from the branches at mutable Option borrows. -/
namespace LinkReference.Equivalence.DriverNoDynamicInfo
open Aeneas.Control Data Control_bald_layout_dyn
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def unchangedLocal (t : Table) (src : String) (first count : Nat) : Bool :=
  (List.range count).all fun i =>
    ((t.row? (first + i)).getD []).all (fun w => w.place != src)

theorem stableState :
    bool_fn_shape.edge? 60 = some (.jump 61) ∧ bool_fn_shape.edge? 61 = some (.jump 166) ∧
    unchangedLocal data_fn_shape "_120" 166 (432 - 166) = true := by decide +kernel

theorem stableOption :
    unchangedLocal data_fn_shape (localName "_744" "_739") 490 (721 - 490) = true := by decide +kernel

def borrow (pc : Nat) (arg dst : String) (chunk : Program) (skip : Nat) : Bool :=
  at? data_fn_shape pc arg == some (.other ("&two-phase-mut " ++ localName "_744" "_739")) &&
  at? data_fn_shape pc dst ==
    some (.call "core::option::{core::option::Option<T>}::as_mut" [.move arg .other]) &&
  bool_fn_shape.edge? pc == some (.jump (pc+1)) &&
  variant chunk ((pc+1)%16) dst noneTag == some skip

open private Control_bald_layout_dyn.blocks0_30 Control_bald_layout_dyn.blocks0_33
  Control_bald_layout_dyn.blocks0_41 Control_bald_layout_dyn.blocks0_43 from Control_bald_layout_dyn

theorem borrows :
    borrow 494 (localName "_806" "_800") (localName "_805" "_799")
      Control_bald_layout_dyn.blocks0_30 524 = true ∧
    borrow 530 (localName "_834" "_826") (localName "_833" "_825")
      Control_bald_layout_dyn.blocks0_33 535 = true ∧
    borrow 536 (localName "_845" "_837") (localName "_844" "_836")
      Control_bald_layout_dyn.blocks0_33 564 = true ∧
    borrow 659 (localName "_993" "_983") (localName "_992" "_982")
      Control_bald_layout_dyn.blocks0_41 699 = true ∧
    borrow 702 (localName "_1054" "_1041") (localName "_1053" "_1040")
      Control_bald_layout_dyn.blocks0_43 711 = true := by decide +kernel

open Control_bald_layout_assign_sections Control_bald_layout_assign_finish

theorem carried :
    unchangedLocal data_fn_prepare "_187" 134 (1117 - 134) = true ∧
    unchangedLocal data_fn_finish "_27" 1 (208 - 1) = true := by decide +kernel

def returnsOk (t : Table) (pc : Nat) (payload : String) : Bool :=
  match at? t pc "_0" with
  | some (.construct _ (some 0) [.move x .other]) => x == payload
  | _ => false

theorem returns :
    returnsOk data_fn_shape 730 (localName "_1078" "_1065") = true ∧
    field data_fn_prepare 1144 (localName "_1920" "_1902") 0 =
      some (.move (localName "_1921" "_1903") .other) ∧
    returnsOk data_fn_prepare 1147 (localName "_1920" "_1902") = true ∧
    returnsOk data_fn_finish 246 "_285" = true := by decide +kernel

#print axioms carried
#print axioms returns
#print axioms stableState
#print axioms stableOption
#print axioms borrows
end LinkReference.Equivalence.DriverNoDynamicInfo
