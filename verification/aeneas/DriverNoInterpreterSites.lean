import Control_bald_layout_assign_sections
import Control_bald_layout_bin_serial
import Control_bald_layout_default_queries

/-! ULLBC normal control sites used by the functional translations.
Extract with scripts/aeneas-control.sh and the following private manifest.

layout-default-queries defaults bald_layout_default_queries::materialize
layout-bin-serial bin bald_layout_bin_serial::bin_impl
layout-assign-sections prepare bald_layout_assign_sections::prepare
layout-assign-sections project prepare::{impl * for *::{closure*}*}::call_once @d.layout.interp_phdr
layout-assign-sections keep prepare::{impl * for *::{closure*}*}::call_once @has_interp_header(opts.lld

The block numbers agree in both profiles. Overflow temporaries shift the
local numbers, so check a whole assignment chain for one profile at a time.
This checks call arguments and copies, not paths through unrelated calls. -/
namespace DriverNoInterpreter.Sites
open Control_bald_layout_default_queries
open Aeneas.Control Control_bald_layout_assign_sections Control_bald_layout_bin_serial
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def ops (p : Program) (pc : Nat) : List Op :=
  (p[pc]?.join.map Block.ops).getD []

private def exitAt (p : Program) (pc : Nat) : Option Exit :=
  p[pc]?.join.map Block.exit

/-- Follow opts.script through the None edge to the new vector in
BinCore. The other edge leads to apply_script_order. -/
theorem script :
    (ops fn_bin 13).head? = some (.assign "_25" "copy _5.script") ∧
    exitAt fn_bin 81 = some (.switch (.variant "_25")
      [("core::option::Option::None",82),("core::option::Option::Some",83)] none) ∧
    ops fn_bin 82 = [.call "_170" "alloc::vec::{alloc::vec::Vec<T>}::new<bald_layout_script_types::ScriptSecPlan>()"] ∧
    exitAt fn_bin 82 = some (.jump 105) ∧ exitAt fn_bin 105 = some (.jump 106) ∧
    exitAt fn_bin 106 = some (.jump 107) ∧
    (ops fn_bin 107)[1]? = some (.assign "_223" "move _170") ∧
    (ops fn_bin 107)[12]? = some (.assign "_216"
      "bald_layout_bin_types::BinCore { outsecs: move _217, placements: move _222, placement_candidates: move _218, script_plans: move _223, merge_inputs: move _224, property_inputs: move _225, riscv_attribute_inputs: move _226, priority_inputs: move _227, link_order_inputs: move _228, stack_exec: move _229, link_warnings: move _230, has_eh_frame: move _231, gnu_text_groups: move _232, prescanned: move _233 }") :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- In materialize, Option.filter on opts.script = None takes the
fallback at 1. Emit every operation through return, including writes.
The only assignment after the filter is the unit return value. -/
def noScript : View Op where
  emit := fun _ b => b.ops
  onEdge := fun pc c => if pc == 1 && c != .other then none else some []

private def filtered : Op := .call "_8" "core::option::{core::option::Option<T>}::filter<&'112 bald_script_sections::Sections, bald_layout_default_queries::materialize::{closure}<'113, '114, '112>>[for<'_0_1> bald_layout_default_queries::materialize::{impl core::ops::function::FnOnce<(&'_3 &'_2 bald_script_sections::Sections,), bool> for bald_layout_default_queries::materialize::{closure}<'_0, '_1, '_2>}<'113, '114, '112, '119>, {built_in impl core::marker::Destruct for bald_layout_default_queries::materialize::{closure}<'113, '114, '112>}, {built_in impl core::marker::Destruct for &'112 bald_script_sections::Sections}](move _9, move _10)"

theorem defaults (w : List Op) :
    Returns fn_defaults noScript w ↔ w =
      [.assign "_9" "copy _2", .assign "_10" "bald_layout_default_queries::materialize::{closure} {  }", filtered,
       .assign "_0" "()"] := by
  rw [traces_exact (budget := 8) (table := [[.assign "_9" "copy _2",
      .assign "_10" "bald_layout_default_queries::materialize::{closure} {  }",
      filtered, .assign "_0" "()"]]) (by decide +kernel), List.mem_singleton]

theorem closures :
    ops fn_project 0 = [.assign "_3" "noretag move _2.0", .assign "_0" "copy (*_3).layout.interp_phdr"] ∧
    ops fn_keep 0 = [.assign "_3" "noretag move _2.0", .assign "_4" "copy (*_1._1)",
      .assign "_5" "copy (*_1._0).magic", .assign "_6" "copy (*_1._0).headerless",
      .call "_0" "bald_layout_segments::headers::has_interp_header(move _4, move _5, move _6)"] :=
  ⟨rfl,rfl⟩

/-- The None edge of the start_stop_renamed iterator skips the
insertion branch and goes straight to unpacking DynShape. -/
theorem skip :
    exitAt fn_prepare 132 = some (.switch (.variant "_167")
      [("core::option::Option::None",133),("core::option::Option::Some",1720)] none) := by
  simp only [exitAt,fn_prepare,Array.getElem?_append,Array.size_append]
  rfl

theorem nameIndex :
    ops fn_prepare 103 = [.assign "_130" "move _89.secs", .assign "_131" "move _89.by_name"] := by
  simp only [ops,fn_prepare,Array.getElem?_append,Array.size_append]
  rfl

theorem interpreter :
    ops fn_prepare 360 =
      [.call "_590" "bald_layout_script_phdr_members::interpreter_section<'8232, '8233, '8234>(move _591, move _595, move _597, move _601)"] ∨
    ops fn_prepare 360 =
      [.call "_588" "bald_layout_script_phdr_members::interpreter_section<'8232, '8233, '8234>(move _589, move _593, move _595, move _599)"] := by
  simp only [ops,fn_prepare,Array.getElem?_append,Array.size_append]
  first | exact .inl rfl | exact .inr rfl

/-- The result of interpreter_section goes into Option.filter,
with the image and lld captured by the second closure. -/
abbrev filteredId (checked : Bool) (block : List Op) : Prop :=
  let x := fun (a b : String) => if checked then a else b
  block = [.assign (x "_606" "_604") "&(*_7.image)",
    .assign (x "_607" "_605") "&_7.lld",
    .assign (x "_605" "_603") (x "bald_layout_assign_sections::prepare::{closure#19} { _0: move _606, _1: move _607 }" "bald_layout_assign_sections::prepare::{closure#19} { _0: move _604, _1: move _605 }"),
    .call (x "_589" "_587") ("core::option::{core::option::Option<T>}::filter<bald_layout_merge_types::OutputSectionId, bald_layout_assign_sections::prepare::{closure#19}<'8344, '8345, '8346, '8347, '8348, '8349, '8350, '8351, '8352, '8353, '8354, '8355>>[for<'_0_1> bald_layout_assign_sections::prepare::{impl core::ops::function::FnOnce<(&'_12 bald_layout_merge_types::OutputSectionId,), bool> for bald_layout_assign_sections::prepare::{closure#19}<'link, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9, '_10, '_11>}<'8344, '8345, '8346, '8347, '8348, '8349, '8350, '8351, '8352, '8353, '8354, '8355, '8368>, {built_in impl core::marker::Destruct for bald_layout_assign_sections::prepare::{closure#19}<'8344, '8345, '8346, '8347, '8348, '8349, '8350, '8351, '8352, '8353, '8354, '8355>}, {built_in impl core::marker::Destruct for bald_layout_merge_types::OutputSectionId}]" ++
      x "(move _590, move _605)" "(move _588, move _603)")]

theorem filterSite : ∃ checked, filteredId checked (ops fn_prepare 361) := by
  simp only [ops,fn_prepare,Array.getElem?_append,Array.size_append]
  first | exact ⟨true,rfl⟩ | exact ⟨false,rfl⟩

/-- Field interp_phdr receives the local produced by the Option.filter
call. Check the temporary and the entire SyntheticLayout constructor. -/
abbrev stored (checked : Bool) (block : List Op) : Prop :=
  let x := fun (a b : String) => if checked then a else b
  block[8]? = some (.assign (x "_1971" "_1953") (x "copy _589" "copy _587")) ∧
  block[16]? = some (.assign (x "_1958" "_1940") (x "bald_layout_types::SyntheticLayout { got: move _1964, got_sec: move _1972, got_addr: move _1973, ppc64_toc: const 0u64, ppc64_tocs: move _1959, ppc64_save_restore: move _1960, got_base: move _1974, got_addr_off_global: move _1961, eh: move _1967, eh_sec: move _1969, eh_hdr_sec: move _1970, interp_phdr: move _1971, iplt: move _1965, iplt_addr: move _1975, igot_addr: move _1976, iplt_resolvers: move _1962, ifunc_sections: move _1966, tls: move _1977, tp_addr: move _1978, gp_addr: move _1963 }" "bald_layout_types::SyntheticLayout { got: move _1946, got_sec: move _1954, got_addr: move _1955, ppc64_toc: const 0u64, ppc64_tocs: move _1941, ppc64_save_restore: move _1942, got_base: move _1956, got_addr_off_global: move _1943, eh: move _1949, eh_sec: move _1951, eh_hdr_sec: move _1952, interp_phdr: move _1953, iplt: move _1947, iplt_addr: move _1957, igot_addr: move _1958, iplt_resolvers: move _1944, ifunc_sections: move _1948, tls: move _1959, tp_addr: move _1960, gp_addr: move _1945 }"))

theorem synthetic : ∃ checked, stored checked (ops fn_prepare 1119) := by
  simp only [ops,fn_prepare,Array.getElem?_append,Array.size_append]
  first | exact ⟨true,rfl,rfl⟩ | exact ⟨false,rfl,rfl⟩

-- Additional executable regression tests for the arguments, header
-- decisions and output records across the large body of prepare.
private def inputs : Bool :=
  let get := ops fn_prepare
  decide ((get 95)[1]? = some (.assign "_89" "move _5.outsecs") ∧
  (get 95)[12]? = some (.assign "_100" "move _5.script_plans") ∧
  get 102 = [.assign "_124" "&mut _89",
    .assign "_123" "&two-phase-mut (*_124)",
    .assign "_125" "copy _7.script",
    .assign "_126" "copy _12",
    .assign "_127" "copy (*_7.image).shared",
    .assign "_128" "copy (*_7.image).headerless",
    .assign "_129" "copy (*_7.image).magic",
    .call "_122" "bald_layout_default_queries::materialize<'3956, '3957>(move _123, move _125, move _126, move _127, move _128, move _129)"] ∧
  get 103 = [.assign "_130" "move _89.secs",
    .assign "_131" "move _89.by_name"] ∧
  get 129 = [.assign "_165" "&(*_4).start_stop_renamed",
    .call "_164" "alloc::vec::{impl core::iter::traits::collect::IntoIterator<&'a T, core::slice::iter::Iter<'a, T>> for &'a alloc::vec::Vec<T>}::into_iter<'4021, (&'4022 [u8], &'4023 [u8]), alloc::alloc::Global>(move _165)"] ∧
  get 130 = [.assign "_166" "move _164"] ∧
  get 131 = [.assign "_169" "&mut _166",
    .assign "_168" "&two-phase-mut (*_169)",
    .call "_167" "core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::next<'4038, '4046, (&'4039 [u8], &'4040 [u8])>(move _168)"] ∧
  exitAt fn_prepare 132 = some (.switch (.variant "_167")
    [("core::option::Option::None",133),("core::option::Option::Some",1720)] none) ∧
  (get 133)[5]? = some (.assign "_187" "move _6.6"))

/-- Local 589 (587 unchecked) is the filter result, not the dynamic
candidate. Follow the independent has_phdr_header result through
header_table to PreparedImage. -/
private def copies (checked : Bool) : Bool :=
  let x := fun (a b : String) => if checked then a else b
  let get := ops fn_prepare
  decide (get 356 = [.assign (x "_594" "_592") "&_130",
    .assign (x "_593" "_591") (x "&(*_594)" "&(*_592)"),
    .call (x "_592" "_590") (x "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'8019, bald_layout_merge_types::OutputSection, alloc::alloc::Global>(move _593)" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'8023, bald_layout_merge_types::OutputSection, alloc::alloc::Global>(move _591)")] ∧
  get 357 = [.assign (x "_591" "_589") (x "&(*_592) with_metadata(read _592.metadata)" "&(*_590) with_metadata(read _590.metadata)"),
    .assign (x "_596" "_594") "&_131",
    .assign (x "_595" "_593") (x "&(*_596)" "&(*_594)"),
    .assign (x "_600" "_598") "&_100",
    .assign (x "_599" "_597") (x "&(*_600)" "&(*_598)"),
    .call (x "_598" "_596") ("alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'8032, bald_layout_script_types::ScriptSecPlan, alloc::alloc::Global>" ++
      x "(move _599)" "(move _597)")] ∧
  get 358 = [.assign (x "_597" "_595") (x "&(*_598) with_metadata(read _598.metadata)" "&(*_596) with_metadata(read _596.metadata)"),
    .assign (x "_603" "_601") "&_187",
    .call (x "_602" "_600") ("core::option::{core::option::Option<T>}::as_ref<'8036, bald_layout_types::DynInfo>" ++
      x "(move _603)" "(move _601)")] ∧
  get 359 = [.assign (x "_604" "_602") "bald_layout_assign_sections::prepare::{closure#18} {  }",
    .call (x "_601" "_599") ("core::option::{core::option::Option<T>}::and_then<&'8114 bald_layout_types::DynInfo, bald_layout_merge_types::OutputSectionId, bald_layout_assign_sections::prepare::{closure#18}<'8115, '8116, '8117, '8118, '8119, '8120, '8121, '8122, '8123, '8114>>[bald_layout_assign_sections::prepare::{impl core::ops::function::FnOnce<(&'_9 bald_layout_types::DynInfo,), core::option::Option<bald_layout_merge_types::OutputSectionId>> for bald_layout_assign_sections::prepare::{closure#18}<'link, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9>}<'8115, '8116, '8117, '8118, '8119, '8120, '8121, '8122, '8123, '8114>, {built_in impl core::marker::Destruct for bald_layout_assign_sections::prepare::{closure#18}<'8115, '8116, '8117, '8118, '8119, '8120, '8121, '8122, '8123, '8114>}]" ++
      x "(move _602, move _604)" "(move _600, move _602)")] ∧
  get 360 = [.call (x "_590" "_588") ("bald_layout_script_phdr_members::interpreter_section<'8232, '8233, '8234>" ++
      x "(move _591, move _595, move _597, move _601)" "(move _589, move _593, move _595, move _599)")] ∧
  filteredId checked (get 361) ∧
  get 362 = [.assign (x "_610" "_608") (x "&_589" "&_587"),
    .call (x "_609" "_607") ("core::option::{core::option::Option<T>}::is_some<'8469, bald_layout_merge_types::OutputSectionId>" ++
      x "(move _610)" "(move _608)")] ∧
  get 363 = [.assign (x "_611" "_609") "copy _7.lld",
    .assign (x "_612" "_610") "copy (*_7.image).magic",
    .assign (x "_613" "_611") "copy (*_7.image).headerless",
    .call (x "_608" "_606") (x "bald_layout_segments::headers::has_phdr_header(move _609, move _611, move _612, move _613)" "bald_layout_segments::headers::has_phdr_header(move _607, move _609, move _610, move _611)")] ∧
  (get 782)[2]? = some (.assign (x "_1515" "_1499") (x "copy _608" "copy _606")) ∧
  (get 782)[5]? = some (.assign (x "_1514" "_1498") (x "(move _1515, move _1516)" "(move _1499, move _1500)")) ∧
  (get 782)[7]? = some (.call (x "_1505" "_1489") (x "bald_layout_section_overlap::header_table<'14377>(move _1506, move _1510, move _1514, move _1518)" "bald_layout_section_overlap::header_table<'14377>(move _1490, move _1494, move _1498, move _1502)")) ∧
  (get 783)[0]? = some (.assign (x "_1503" "_1487") (x "copy _1505.0" "copy _1489.0")) ∧
  (get 783)[1]? = some (.assign (x "_1504" "_1488") (x "copy _1505.1" "copy _1489.1")) ∧
  stored checked (get 1119) ∧
  (get 1125)[4]? = some (.assign (x "_1984" "_1966") (x "copy _1503" "copy _1487")) ∧
  (get 1125)[5]? = some (.assign (x "_1985" "_1967") (x "copy _1504" "copy _1488")) ∧
  (get 1128)[3]? = some (.assign (x "_1979" "_1961") (x "bald_layout_assign_state::PreparedImage { base: move _1980, page: move _1981, note_groups: move _1982, one_segment: move _1983, phdr: move _1984, phnum: move _1985, spare_program_headers: move _1986, segments: move _1987, file_data_end: move _1988, relro_addr: move _1989, relro_offset: move _1990, relro_size: move _1991, stack_exec: move _1993, filler: move _1994, incremental: move _1995 }" "bald_layout_assign_state::PreparedImage { base: move _1962, page: move _1963, note_groups: move _1964, one_segment: move _1965, phdr: move _1966, phnum: move _1967, spare_program_headers: move _1968, segments: move _1969, file_data_end: move _1970, relro_addr: move _1971, relro_offset: move _1972, relro_size: move _1973, stack_exec: move _1975, filler: move _1976, incremental: move _1977 }")) ∧
  (get 1130)[1]? = some (.assign (x "_1921" "_1903") (x "bald_layout_assign_state::PreparedLayout { sections: move _1922, metadata: move _1953, synthetic: move _1958, abs64_sites: move _1954, auth_data_sites: move _1955, global_flags: move _1956, dyn_info: move _1957, image: move _1979, script: move _1996 }" "bald_layout_assign_state::PreparedLayout { sections: move _1904, metadata: move _1935, synthetic: move _1940, abs64_sites: move _1936, auth_data_sites: move _1937, global_flags: move _1938, dyn_info: move _1939, image: move _1961, script: move _1978 }")))

#guard inputs && (copies true || copies false)

#print axioms defaults
#print axioms script
#print axioms closures
#print axioms skip
#print axioms nameIndex
#print axioms interpreter
#print axioms filterSite
#print axioms synthetic
end DriverNoInterpreter.Sites
