import DriverInputGroupsCaller

/-! Script-vector operands on the successful direct arm of expand_inputs_mode.
Use the existing open_groups, registry, place and push_into control cuts.
Follow the empty deferred iterator to the actual ExpandedInputs constructor.
Normal borrows, Vec operations, iteration, drops and slice semantics assumed. -/
namespace LinkReference.Equivalence.DriverSetupEntry
open Aeneas.Control Data Control_bald_input Control_bald_input_expansion_group
open DriverProductionRoot.Groups

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

private def check (t : Table) (i : Nat) (ws : List Write) :=
  decide (t.row? i = some ws)

private def mv (s : String) := Arg.move s .other

/-- Check the two any predicates, the Ok(None) return, the initial
literal_bindings value, its move into OpenedGroups and the unpack. -/
def registryRows : Bool :=
  decide (traces fn_literal file 6 = some [[0,4,5]]) &&
  decide (traces fn_registered (noPlan true) 6 = some [[0,1,9,10]]) &&
  decide (traces fn_registry (registry true) 20 =
    some [[0,1,2,3,9,10,11,13,14,15,149,150,151]]) &&
  decide (traces fn_groups finish 40 = some [[53,54,55,56,78,79,80,81,82,83,84,150,151,
    152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,243]]) &&
  check data_fn_literal 4 [⟨"_0",.use (.bool false)⟩] &&
  check data_fn_registered 9 [⟨"_0",.use (.bool false)⟩] &&
  (match data_fn_registry.row? 149 with
   | some [⟨"_22",.construct opt (some 0) []⟩,
       ⟨"_0",.construct res (some 0) [.move "_22" .other]⟩] =>
     opt.startsWith "core::option::Option<" && res.startsWith "core::result::Result<"
   | _ => false) &&
  (match data_fn_groups.row? 79, data_fn_groups.row? 153 with
   | some (⟨"_311",.construct opt (some 0) []⟩ :: _),
     some [_,_,⟨"_373",.use (.move "_311" .other)⟩,
       ⟨"_370",.construct opened none [_,_,.move "_373" .other]⟩] =>
     opt.startsWith "core::option::Option<" && opened.startsWith "bald_input::OpenedGroups<"
   | _,_ => false) &&
  check data_fn_mode 5 [⟨"_11",.use (mv "_14.ranks")⟩,⟨"_12",.use (mv "_14.groups")⟩,
    ⟨"_13",.use (mv "_14.literal_bindings")⟩]

/-- The last two arguments of place are out and scripts respectively.
The One arm consumes the entire group payload into out alone. -/
def pushing (t : Table) : Bool :=
  check data_fn_mode 261 [
    ⟨"_158",.other "&mut (*_159)"⟩,⟨"_157",.other "&two-phase-mut (*_158)"⟩,
    ⟨"_163",.other "&mut _52"⟩,⟨"_162",.other "&two-phase-mut (*_163)"⟩,
    ⟨"_165",.other "&mut _41"⟩,⟨"_164",.other "&two-phase-mut (*_165)"⟩,
    ⟨"_167",.other "&mut _49"⟩,⟨"_166",.other "&two-phase-mut (*_167)"⟩,
    ⟨"_154",.call "bald_input_expansion_group::{bald_input_expansion_group::RawGroup<'link>}::place"
      (["_155","_156","_157","_162","_164","_166"].map mv)⟩] &&
  check data_fn_place 31 [
    ⟨"_54",.other "&two-phase-mut (*_5)"⟩,⟨"_55",.other "&two-phase-mut (*_6)"⟩,
    ⟨"_46",.call "bald_input_expansion_group::{bald_input_expansion_group::RawGroup<'link>}::push_into"
      [mv "_47",mv "_54",mv "_55"]⟩] &&
  check t 1 [⟨"_4",.use (mv "(_1 as variant bald_input_expansion_group::RawGroup::One)._0")⟩,
    ⟨"_5",.other "&two-phase-mut (*_2)"⟩,⟨"_6",.use (mv "_4")⟩,
    ⟨"_0",.call "alloc::vec::{alloc::vec::Vec<T>}::push" [mv "_5",mv "_6"]⟩]

def pushRows :=
  decide (traces fn_mode (step true) 30 = some [[85,86,225,226,227,230,231,232,233,
    234,235,236,237,239,241,248,249,259,260,261]]) &&
  decide (traces fn_place (placing true) 25 =
    some [[0,1,2,3,4,5,6,7,13,14,15,16,20,22,23,24,27,28,29,30,31]]) &&
  decide (traces fn_push (region 0 [(0,one)] [1]) 5 = some [[0,1]]) &&
  pushing data_fn_push

private def donePath := region 85 [(86,.arm "core::option::Option::None"),
  (94,.arm "core::option::Option::None"),(99,flag true),(118,flag false),(124,.other)] [141]

def finishing (t : Table) : Bool :=
  decide (traces fn_mode donePath 42 = some [[85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,
    100,113,114,115,116,117,118,120,121,122,123,124,140,141]]) &&
  check t 20 [⟨"_49",.call "alloc::vec::{alloc::vec::Vec<T>}::new" []⟩] &&
  check t 98 [⟨"_228",.other "&(*_8) with_metadata(read _8.metadata)"⟩,
    ⟨"_227",.call "core::slice::{[T]}::is_empty" [mv "_228"]⟩] &&
  check t 117 [⟨"_263",.other "&_13"⟩,
    ⟨"_262",.call "core::option::{core::option::Option<T>}::is_some" [mv "_263"]⟩] &&
  (match t.row? 141 with
   | some [⟨"_289",.use (.move "_49" .other)⟩,
       ⟨"_283",.construct name none [_,_,_,.move "_289" .other]⟩] =>
     name.startsWith "bald_input_types::ExpandedInputs<"
   | _ => false)

def finishRows := finishing data_fn_mode

theorem registryOK : registryRows = true := by
  unfold registryRows
  rw [(guards true).2.1,(guards true).2.2,registryCases.1,returned]
  decide +kernel
theorem pushOK : pushRows = true := by
  unfold pushRows
  rw [placement.1,pushed.2.1,pushed.2.2.1]
  decide +kernel
theorem finishOK : finishRows = true := by decide +kernel

#print axioms registryOK
#print axioms pushOK
#print axioms finishOK
end LinkReference.Equivalence.DriverSetupEntry
