import DriverResolutionStateBinder
import DriverBinderInstallBody

/-! Follow the script layout shared by the WithoutGc closure and the
diagnostic input. Use the symbol in the reached MIR call to find its
body in the generated program table. The exact generic signatures and
closure fields are also pinned by DriverResolutionState.guards,
captured, binder, diagnosis, resolveFinish and postBind. -/
open Aeneas.Control Control_bald_elf_finish_resolution
namespace bald_undefined_diagnose.DriverBinderInstall
open DriverResolutionState
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Both successful prefixes (with or without eh_frame_hdr). A break
before binding cannot reach this region. -/
def before (eh : Bool) := walk fn_bind.toList (fun
  | .value "move _5" => some (.arm (toString eh))
  | .variant "_7" => some (.arm "core::ops::control_flow::ControlFlow::Continue")
  | _ => none) 32 24 0

theorem startBind (eh : Bool) :
    before eh = some ((if eh then [0,1,2,3,4,5,6] else [0,1,19]) ++
      [20,21,22,23,24,25,26,27,28,29,30,31,32]) := by
  unfold before
  simp only [fn_bind,Array.toList_append,List.append_assoc]
  cases eh <;> rfl

/-- In order, resolve.script.as_deref, late_constraints = false,
closure capture, the mutable closure invocation, and the same _73
copied into UndefinedDiagnosticInputs.script. -/
theorem outer (allocate print : Bool) :
    (path allocate print).map (List.filter fun pc => pc ∈ [46,51,126,141,483,488]) =
    some [46,51,126,141,483,488] := by
  rw [reached]
  cases allocate <;> cases print <;> rfl

/-- Captures 2 and 5 of _174, as numbered by captured. The exact
closure invocation and the destination of _648 are checked by binder
and diagnosis respectively. -/
theorem layout :
    (instructions fn_run.toList 46)[0]? = some (.assign "_74" "&_9.script") ∧
    instructions fn_run.toList 51 = [.assign "_75" "const false"] ∧
    (instructions fn_run.toList 126)[2]? = some (.assign "_177" "&_73") ∧
    (instructions fn_run.toList 126)[5]? = some (.assign "_180" "&_75") ∧
    (instructions fn_run.toList 141)[1]? = some (.assign "_293" "&mut _174") ∧
    (instructions fn_run.toList 483)[3]? = some (.assign "_648" "copy _73") := by
  simp only [fn_run,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Inspect the actual ordered operations. The captured layout feeds
filter and map. _19 is their defaulted Vec. At the GNU site _28 is
the resolution local of resolve_finish, borrowed through _218. -/
def select : Op → Bool
  | .assign dst _ | .call dst _ =>
    dst ∈ ["_22","_21","_20","_19","_210","_216","_218","_217","_215"]
  | _ => false

def slice (eh : Bool) : Option (List Op) := do
  let pre ← before eh
  let post ← finishPath
  return ((pre.dropLast ++ post).flatMap (instructions fn_bind.toList)).filter select

private def filterCall := "core::option::{core::option::Option<T>}::filter<&'1592 bald_script_sections::Sections, bald_elf_finish_resolution::resolution::run::{closure#7}::{closure}<'1593, '1594, '1595, '1596, '1597, '1598, '1599, '1600, '1601, '1602, '1603, '1604, '1605, '1606, '1607, '1608, '1609, '1610, '1611, '1612, '1613, '1614, '1615, '1616, '1617, '1618, '1619, '1620, '1621, '1622, '1623, '1624, '1625, '1626, '1627, '1628, '1629, '1630, '1631, '1632, '1592, '1634>>[for<'_0_1> bald_elf_finish_resolution::resolution::run::{closure#7}::{impl core::ops::function::FnOnce<(&'_42 &'_40 bald_script_sections::Sections,), bool> for bald_elf_finish_resolution::resolution::run::{closure#7}::{closure}<'link, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11, '_12, '_13, '_14, '_15, '_16, '_17, '_18, '_19, '_20, '_21, '_22, '_23, '_24, '_25, '_26, '_27, '_28, '_29, '_30, '_31, '_32, '_33, '_34, '_35, '_36, '_37, '_38, '_39, '_40, '_41>}<'1593, '1594, '1595, '1596, '1597, '1598, '1599, '1600, '1601, '1602, '1603, '1604, '1605, '1606, '1607, '1608, '1609, '1610, '1611, '1612, '1613, '1614, '1615, '1616, '1617, '1618, '1619, '1620, '1621, '1622, '1623, '1624, '1625, '1626, '1627, '1628, '1629, '1630, '1631, '1632, '1592, '1634, '1677>, {built_in impl core::marker::Destruct for bald_elf_finish_resolution::resolution::run::{closure#7}::{closure}<'1593, '1594, '1595, '1596, '1597, '1598, '1599, '1600, '1601, '1602, '1603, '1604, '1605, '1606, '1607, '1608, '1609, '1610, '1611, '1612, '1613, '1614, '1615, '1616, '1617, '1618, '1619, '1620, '1621, '1622, '1623, '1624, '1625, '1626, '1627, '1628, '1629, '1630, '1631, '1632, '1592, '1634>}, {built_in impl core::marker::Destruct for &'1592 bald_script_sections::Sections}](move _22, move _23)"

private def mapCall := "core::option::{core::option::Option<T>}::map<&'2338 bald_script_sections::Sections, alloc::vec::Vec<(alloc::vec::Vec<u8>, bald_resolve_types::RejectedSymbol)>, bald_elf_finish_resolution::resolution::run::{closure#7}::{closure#1}<'2339, '2340, '2341, '2342, '2343, '2344, '2345, '2346, '2347, '2348, '2349, '2350, '2351, '2352, '2353, '2354, '2355, '2356, '2357, '2358, '2359, '2360, '2361, '2362, '2363, '2364, '2365, '2366, '2367, '2368, '2369, '2370, '2371, '2372, '2373, '2374, '2375, '2376, '2377, '2378, '2338, '2380, '2381, '2382>>[bald_elf_finish_resolution::resolution::run::{closure#7}::{impl core::ops::function::FnOnce<(&'_40 bald_script_sections::Sections,), alloc::vec::Vec<(alloc::vec::Vec<u8>, bald_resolve_types::RejectedSymbol)>> for bald_elf_finish_resolution::resolution::run::{closure#7}::{closure#1}<'link, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11, '_12, '_13, '_14, '_15, '_16, '_17, '_18, '_19, '_20, '_21, '_22, '_23, '_24, '_25, '_26, '_27, '_28, '_29, '_30, '_31, '_32, '_33, '_34, '_35, '_36, '_37, '_38, '_39, '_40, '_41, '_42, '_43>}<'2339, '2340, '2341, '2342, '2343, '2344, '2345, '2346, '2347, '2348, '2349, '2350, '2351, '2352, '2353, '2354, '2355, '2356, '2357, '2358, '2359, '2360, '2361, '2362, '2363, '2364, '2365, '2366, '2367, '2368, '2369, '2370, '2371, '2372, '2373, '2374, '2375, '2376, '2377, '2378, '2338, '2380, '2381, '2382>, {built_in impl core::marker::Destruct for bald_elf_finish_resolution::resolution::run::{closure#7}::{closure#1}<'2339, '2340, '2341, '2342, '2343, '2344, '2345, '2346, '2347, '2348, '2349, '2350, '2351, '2352, '2353, '2354, '2355, '2356, '2357, '2358, '2359, '2360, '2361, '2362, '2363, '2364, '2365, '2366, '2367, '2368, '2369, '2370, '2371, '2372, '2373, '2374, '2375, '2376, '2377, '2378, '2338, '2380, '2381, '2382>}](move _21, move _25)"

private def defaultCall := "core::option::{core::option::Option<T>}::unwrap_or_default<alloc::vec::Vec<(alloc::vec::Vec<u8>, bald_resolve_types::RejectedSymbol)>>[alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}<(alloc::vec::Vec<u8>, bald_resolve_types::RejectedSymbol)>](move _20)"

/-- Resolve the production invocation, including its argument places.
The three preceding library invocations are checked in operands. -/
def resolveSite : List Op → Option Program
  | [.assign "_22" "copy (*(*_1)._2)",.call "_21" _,.call "_20" _,.call "_19" _,
     .assign "_210" "copy (*(*_1)._5)",.assign "_216" "move _19",
     .assign "_218" "&mut _28",.assign "_217" "&two-phase-mut (*_218)",.call "_215" invoke] => do
    let (_,body) ← Control_bald_script_rejected.programs.find? fun entry =>
      invoke == entry.1 ++ "<'7629, '7630>(move _216, move _217)"
    return body
  | _ => none

def callee (eh : Bool) := (slice eh).bind resolveSite

theorem lateOff :
    fn_bind.toList[94]?.join.map Block.exit =
      some (.switch (.value "move _210") [("true",95),("false",99)] none) ∧
    finishChoice (.value "move _210") = some (.arm "false") := by
  simp only [fn_bind,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl⟩

private theorem operands (eh : Bool) : slice eh = some
    [.assign "_22" "copy (*(*_1)._2)",.call "_21" filterCall,.call "_20" mapCall,.call "_19" defaultCall,
     .assign "_210" "copy (*(*_1)._5)",.assign "_216" "move _19",
     .assign "_218" "&mut _28",.assign "_217" "&two-phase-mut (*_218)",.call "_215" "bald_script_rejected::install<'7629, '7630>(move _216, move _217)"] := by
  unfold slice
  rw [startBind,finishReached]
  simp only [fn_bind,Array.toList_append,List.append_assoc]
  cases eh <;> rfl

theorem linked (eh : Bool) : callee eh = some Control_bald_script_rejected.fn_install := by
  rw [callee,operands]
  rfl

#print axioms startBind
#print axioms outer
#print axioms layout
#print axioms lateOff
#print axioms linked
end bald_undefined_diagnose.DriverBinderInstall
