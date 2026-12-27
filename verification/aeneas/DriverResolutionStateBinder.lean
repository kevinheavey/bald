import DriverResolutionStateControl
import DriverResolutionStateFields

/-! LinkRoutes marks the call to resolve_finish inside closure #7. Cover
the gap from that site to its successful return to run. This extension
uses empty wrap, absent archive visibility policy, no DSO or LTO IR.
The proof starting outside the closure does not depend on this extension. -/
namespace bald_undefined_diagnose.DriverResolutionState
open Aeneas.Control Control_bald_elf_finish_resolution
open bald_resolve_types (Resolution)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def finishChoice : Test → Option Choice
  | .variant "_29" => some (.arm "core::ops::control_flow::ControlFlow::Continue")
  | .variant "(*(*_1)._4).lto_ir" | .variant "_114" => some .other
  | .value "move _142" | .value "move _201" => some (.arm "true")
  | .value "move _192" | .value "move _210" | .value "move _219" => some (.arm "false")
  | _ => none

def finishPath := walk fn_bind.toList finishChoice 136 40 32

theorem finishReached : finishPath = some
    [32,33,34,35,36,37,55,56,57,62,63,64,65,78,79,80,86,87,88,94,99,100,106,107,108,109,110,136] := by
  unfold finishPath
  simp only [fn_bind,Array.toList_append,List.append_assoc]
  rfl

theorem finishVariants :
    (fn_bind.toList[37]?.join.map Block.exit) = some
      (.switch (.variant "(*(*_1)._4).lto_ir") [("core::option::Option::Some",38)] (some 55)) ∧
    (fn_bind.toList[57]?.join.map Block.exit) = some
      (.switch (.variant "_114") [("core::option::Option::Some",58)] (some 62)) ∧
    (fn_bind.toList[136]?.join.map Block.exit) = some .ret := by
  simp only [fn_bind,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl⟩

inductive FinishSite where
  | bounds | provides | install

def finishSite : Op → Option FinishSite
  | .call "_109" _ => some .bounds
  | .call "_184" _ => some .provides
  | .call "_215" _ => some .install
  | _ => none

def finishRoute :=
  finishPath.map fun blocks => (blocks.flatMap (ops fn_bind.toList)).filterMap finishSite

theorem finishSites : finishRoute = some [.bounds,.provides,.install] := by
  unfold finishRoute
  rw [finishReached]
  simp only [fn_bind,Array.toList_append,List.append_assoc]
  rfl

/-- The three calls return Unit and write back the mutable borrow.
Their remaining arguments are fixed at the sites below. -/
structure BinderCalls (σ : Type) [Foreign σ] where
  default_bounds : Resolution (σ := σ) → Resolution (σ := σ)
  apply_common_provides : Resolution (σ := σ) → Resolution (σ := σ)
  install : Resolution (σ := σ) → Resolution (σ := σ)

variable {σ : Type} [Foreign σ]

def finishState (calls : BinderCalls σ) (bound : Resolution (σ := σ)) :=
  finishRoute.map fun sites => sites.foldl (fun r site =>
    match site with
    | .bounds => calls.default_bounds r
    | .provides => calls.apply_common_provides r
    | .install => calls.install r) bound

theorem finishResult (calls : BinderCalls σ) (bound : Resolution (σ := σ))
    (noScript : calls.default_bounds bound = bound)
    (noCommon : calls.apply_common_provides bound = bound)
    (noRejected : calls.install bound = bound) :
    finishState calls bound = some bound := by
  simp [finishState,finishSites,noScript,noCommon,noRejected]

theorem captured :
    (instructions fn_run.toList 126).take 20 = [.assign "_175" "&_17",
      .assign "_176" "&(*_21) with_metadata(read _21.metadata)",
      .assign "_177" "&_73",
      .assign "_178" "&mut _111",
      .assign "_179" "&_9",
      .assign "_180" "&_75",
      .assign "_181" "&(*_3)",
      .assign "_182" "&(*_2)",
      .assign "_183" "&_11",
      .assign "_184" "&_30",
      .assign "_185" "&(*_29) with_metadata(read _29.metadata)",
      .assign "_186" "&(*_22) with_metadata(read _22.metadata)",
      .assign "_187" "&_18.version_script",
      .assign "_188" "&(*_18.needed)",
      .assign "_189" "&(*_67) with_metadata(read _67.metadata)",
      .assign "_190" "&_110",
      .assign "_191" "&_121",
      .assign "_192" "&(*_16)",
      .assign "_193" "&_25",
      .assign "_174" "bald_elf_finish_resolution::resolution::run::{closure#7} { _0: move _175, _1: move _176, _2: move _177, _3: move _178, _4: move _179, _5: move _180, _6: move _181, _7: move _182, _8: move _183, _9: move _184, _10: move _185, _11: move _186, _12: move _187, _13: move _188, _14: move _189, _15: move _190, _16: move _191, _17: move _192, _18: move _193 }"] := by
  simp only [fn_run,Array.toList_append,List.append_assoc]
  rfl

theorem resolveFinish :
    instructions fn_bind.toList 20 = [.assign "_22" "copy (*(*_1)._2)",
      .assign "_24" "&(*(*_1)._5)",
      .assign "_23" "bald_elf_finish_resolution::resolution::run::{closure#7}::{closure} { _0: move _24 }",
      .call "_21" "core::option::{core::option::Option<T>}::filter<&'1592 bald_script_sections::Sections, bald_elf_finish_resolution::resolution::run::{closure#7}::{closure}<'1593, '1594, '1595, '1596, '1597, '1598, '1599, '1600, '1601, '1602, '1603, '1604, '1605, '1606, '1607, '1608, '1609, '1610, '1611, '1612, '1613, '1614, '1615, '1616, '1617, '1618, '1619, '1620, '1621, '1622, '1623, '1624, '1625, '1626, '1627, '1628, '1629, '1630, '1631, '1632, '1592, '1634>>[for<'_0_1> bald_elf_finish_resolution::resolution::run::{closure#7}::{impl core::ops::function::FnOnce<(&'_42 &'_40 bald_script_sections::Sections,), bool> for bald_elf_finish_resolution::resolution::run::{closure#7}::{closure}<'link, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11, '_12, '_13, '_14, '_15, '_16, '_17, '_18, '_19, '_20, '_21, '_22, '_23, '_24, '_25, '_26, '_27, '_28, '_29, '_30, '_31, '_32, '_33, '_34, '_35, '_36, '_37, '_38, '_39, '_40, '_41>}<'1593, '1594, '1595, '1596, '1597, '1598, '1599, '1600, '1601, '1602, '1603, '1604, '1605, '1606, '1607, '1608, '1609, '1610, '1611, '1612, '1613, '1614, '1615, '1616, '1617, '1618, '1619, '1620, '1621, '1622, '1623, '1624, '1625, '1626, '1627, '1628, '1629, '1630, '1631, '1632, '1592, '1634, '1677>, {built_in impl core::marker::Destruct for bald_elf_finish_resolution::resolution::run::{closure#7}::{closure}<'1593, '1594, '1595, '1596, '1597, '1598, '1599, '1600, '1601, '1602, '1603, '1604, '1605, '1606, '1607, '1608, '1609, '1610, '1611, '1612, '1613, '1614, '1615, '1616, '1617, '1618, '1619, '1620, '1621, '1622, '1623, '1624, '1625, '1626, '1627, '1628, '1629, '1630, '1631, '1632, '1592, '1634>}, {built_in impl core::marker::Destruct for &'1592 bald_script_sections::Sections}](move _22, move _23)"] ∧
    instructions fn_bind.toList 21 = [.assign "_26" "&(*(*_1)._5)",
      .assign "_27" "&_4",
      .assign "_25" "bald_elf_finish_resolution::resolution::run::{closure#7}::{closure#1} { _0: move _26, _1: move _27 }",
      .call "_20" "core::option::{core::option::Option<T>}::map<&'2338 bald_script_sections::Sections, alloc::vec::Vec<(alloc::vec::Vec<u8>, bald_resolve_types::RejectedSymbol)>, bald_elf_finish_resolution::resolution::run::{closure#7}::{closure#1}<'2339, '2340, '2341, '2342, '2343, '2344, '2345, '2346, '2347, '2348, '2349, '2350, '2351, '2352, '2353, '2354, '2355, '2356, '2357, '2358, '2359, '2360, '2361, '2362, '2363, '2364, '2365, '2366, '2367, '2368, '2369, '2370, '2371, '2372, '2373, '2374, '2375, '2376, '2377, '2378, '2338, '2380, '2381, '2382>>[bald_elf_finish_resolution::resolution::run::{closure#7}::{impl core::ops::function::FnOnce<(&'_40 bald_script_sections::Sections,), alloc::vec::Vec<(alloc::vec::Vec<u8>, bald_resolve_types::RejectedSymbol)>> for bald_elf_finish_resolution::resolution::run::{closure#7}::{closure#1}<'link, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11, '_12, '_13, '_14, '_15, '_16, '_17, '_18, '_19, '_20, '_21, '_22, '_23, '_24, '_25, '_26, '_27, '_28, '_29, '_30, '_31, '_32, '_33, '_34, '_35, '_36, '_37, '_38, '_39, '_40, '_41, '_42, '_43>}<'2339, '2340, '2341, '2342, '2343, '2344, '2345, '2346, '2347, '2348, '2349, '2350, '2351, '2352, '2353, '2354, '2355, '2356, '2357, '2358, '2359, '2360, '2361, '2362, '2363, '2364, '2365, '2366, '2367, '2368, '2369, '2370, '2371, '2372, '2373, '2374, '2375, '2376, '2377, '2378, '2338, '2380, '2381, '2382>, {built_in impl core::marker::Destruct for bald_elf_finish_resolution::resolution::run::{closure#7}::{closure#1}<'2339, '2340, '2341, '2342, '2343, '2344, '2345, '2346, '2347, '2348, '2349, '2350, '2351, '2352, '2353, '2354, '2355, '2356, '2357, '2358, '2359, '2360, '2361, '2362, '2363, '2364, '2365, '2366, '2367, '2368, '2369, '2370, '2371, '2372, '2373, '2374, '2375, '2376, '2377, '2378, '2338, '2380, '2381, '2382>}](move _21, move _25)"] ∧
    instructions fn_bind.toList 22 = [.call "_19" "core::option::{core::option::Option<T>}::unwrap_or_default<alloc::vec::Vec<(alloc::vec::Vec<u8>, bald_resolve_types::RejectedSymbol)>>[alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}<(alloc::vec::Vec<u8>, bald_resolve_types::RejectedSymbol)>](move _20)"] ∧
    instructions fn_bind.toList 32 = [.assign "_79" "copy (*(*_1)._12)",
      .assign "_34" "bald_resolve_run::ResolveInputs { options: move _35, version_script: move _79, storage: move _37, excluded_libraries: move _40, excluded_lto: move _47, files: move _50, discarded: move _51, orphans: move _55, needed: move _57, dsos: move _56, dynamic: move _61, undefined: move _63, just_symbols: move _64, script_symbols: move _71, script_reads: move _75, phys_start_stop: move _77 }",
      .call "_30" "bald_resolve_run::resolve_finish<'4474, '4475, '4476, '4477>(move _31, move _32, move _33, move _34)"] ∧
    instructions fn_bind.toList 33 = [.call "_29" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<bald_resolve_types::Resolution<'4479>, anyhow::Error>(move _30)"] ∧
    instructions fn_bind.toList 35 = [.assign "_82" "move (_29 as variant core::ops::control_flow::ControlFlow::Continue)._0",
      .assign "_28" "move _82"] := by
  simp only [fn_bind,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem postBind :
    instructions fn_bind.toList 55 = [.assign "_110" "copy (*(*_1)._2)",
      .assign "_112" "&mut _28",
      .assign "_111" "&two-phase-mut (*_112)",
      .assign "_113" "copy (*(*_1)._4).relocatable",
      .call "_109" "bald_elf_common_policy::default_bounds<'4560, '4561, '4562>(move _110, move _111, move _113)"] ∧
    instructions fn_bind.toList 56 = [.assign "_115" "copy (*(*_1)._8)",
      .assign "_117" "&(*(*_1)._4).relocatable",
      .assign "_118" "&(*(*_1)._4).symbols.ld_lld",
      .assign "_116" "bald_elf_finish_resolution::resolution::run::{closure#7}::{closure#4} { _0: move _117, _1: move _118 }",
      .call "_114" "core::option::{core::option::Option<T>}::filter<&'4915 bald_elf_common_policy::ArchiveVisibility<'4916>, bald_elf_finish_resolution::resolution::run::{closure#7}::{closure#4}<'4917, '4918, '4919, '4920, '4921, '4922, '4923, '4924, '4925, '4926, '4927, '4928, '4929, '4930, '4931, '4932, '4933, '4934, '4935, '4936, '4937, '4938, '4939, '4940, '4941, '4942, '4943, '4944, '4945, '4946, '4947, '4948, '4949, '4950, '4951, '4952, '4953, '4954, '4955, '4956, '4915, '4916, '4959, '4960>>[for<'_0_1> bald_elf_finish_resolution::resolution::run::{closure#7}::{impl core::ops::function::FnOnce<(&'_44 &'_40 bald_elf_common_policy::ArchiveVisibility<'_41>,), bool> for bald_elf_finish_resolution::resolution::run::{closure#7}::{closure#4}<'link, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11, '_12, '_13, '_14, '_15, '_16, '_17, '_18, '_19, '_20, '_21, '_22, '_23, '_24, '_25, '_26, '_27, '_28, '_29, '_30, '_31, '_32, '_33, '_34, '_35, '_36, '_37, '_38, '_39, '_40, '_41, '_42, '_43>}<'4917, '4918, '4919, '4920, '4921, '4922, '4923, '4924, '4925, '4926, '4927, '4928, '4929, '4930, '4931, '4932, '4933, '4934, '4935, '4936, '4937, '4938, '4939, '4940, '4941, '4942, '4943, '4944, '4945, '4946, '4947, '4948, '4949, '4950, '4951, '4952, '4953, '4954, '4955, '4956, '4915, '4916, '4959, '4960, '5005>, {built_in impl core::marker::Destruct for bald_elf_finish_resolution::resolution::run::{closure#7}::{closure#4}<'4917, '4918, '4919, '4920, '4921, '4922, '4923, '4924, '4925, '4926, '4927, '4928, '4929, '4930, '4931, '4932, '4933, '4934, '4935, '4936, '4937, '4938, '4939, '4940, '4941, '4942, '4943, '4944, '4945, '4946, '4947, '4948, '4949, '4950, '4951, '4952, '4953, '4954, '4955, '4956, '4915, '4916, '4959, '4960>}, {built_in impl core::marker::Destruct for &'4915 bald_elf_common_policy::ArchiveVisibility<'4916>}](move _115, move _116)"] ∧
    instructions fn_bind.toList 63 = [.assign "_143" "&(*(*_1)._11) with_metadata(read (*_1)._11.metadata)",
      .call "_142" "core::slice::{[T]}::is_empty<'5420, bald_dynamic::SharedObject<'5416>>(move _143)"] ∧
    instructions fn_bind.toList 78 = [.assign "_186" "&mut _28",
      .assign "_185" "&two-phase-mut (*_186)",
      .assign "_190" "&(*(*_1)._3)",
      .assign "_189" "&(*_190)",
      .call "_188" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'6308, (&'6304 [u8], bool, bool), alloc::alloc::Global>(move _189)"] ∧
    instructions fn_bind.toList 79 = [.assign "_187" "&(*_188) with_metadata(read _188.metadata)",
      .assign "_191" "copy (*(*_1)._4).symbols.ld_lld",
      .call "_184" "bald_resolve_dso_types::apply_common_provides<'6369, '6370, '6371, '6372>(move _185, move _187, move _191)"] ∧
    instructions fn_bind.toList 80 = [.assign "_192" "copy (*(*_1)._4).symbols.ld_lld"] ∧
    instructions fn_bind.toList 86 = [.assign "_202" "&(*(*(*_1)._4).wrap) with_metadata(read (*(*_1)._4).wrap.metadata)",
      .call "_201" "core::slice::{[T]}::is_empty<'7474, alloc::string::String>(move _202)"] ∧
    instructions fn_bind.toList 94 = [.assign "_210" "copy (*(*_1)._5)"] ∧
    instructions fn_bind.toList 99 = [.assign "_216" "move _19",
      .assign "_218" "&mut _28",
      .assign "_217" "&two-phase-mut (*_218)",
      .call "_215" "bald_script_rejected::install<'7629, '7630>(move _216, move _217)"] ∧
    instructions fn_bind.toList 100 = [.assign "_219" "copy (*(*_1)._4).symbols.ld_lld"] ∧
    instructions fn_bind.toList 107 = [.assign "_227" "move _28",
      .assign "_0" "core::result::Result::Ok { _0: move _227 }"] := by
  simp only [fn_bind,Array.toList_append,List.append_assoc]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms finishReached
#print axioms finishVariants
#print axioms finishSites
#print axioms finishResult
#print axioms captured
#print axioms resolveFinish
#print axioms postBind
end bald_undefined_diagnose.DriverResolutionState
