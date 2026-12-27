import Control_bald_layout_dyn_inputs
import Control_bald_layout_dyn
import Control_bald_layout_assign_sections
import Control_bald_layout_assign_finish
import Control_bald_layout_ifunc_aliases
import Control_bald_layout_import_flags

/-! Normal MIR paths and copy sites for the projection in DriverNoIPLT.
The selectors are collect, build_dynamic_shape (shape), prepare, finish,
exported::mark_words (mark) and order::ranks (ranks). The choices below
describe the ordinary GNU route. They are not an evaluator of operands. -/
namespace LinkReference.Equivalence.DriverNoIPLT.Stores
open Aeneas.Control Control_bald_layout_dyn_inputs Control_bald_layout_dyn
  Control_bald_layout_assign_sections Control_bald_layout_assign_finish
  Control_bald_layout_ifunc_aliases Control_bald_layout_import_flags
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Reassociate array lookups without reducing thousands of appends.
This is extensionally the original program lookup at every pc. -/
structure Index where
  size : Nat
  get : Nat → Option (Option Block)

def index (p : Program) : Index := ⟨p.size,fun i => p[i]?⟩

def combine (a b : Index) : Index :=
  ⟨a.size+b.size,fun i => if i < a.size then a.get i else b.get (i-a.size)⟩

theorem append (a b : Program) : index (a ++ b) = combine (index a) (index b) := by
  simp only [index,combine,Array.size_append,Array.getElem?_append]
  rfl

def site (p : Index) (pc i : Nat) : Option Op := do
  let b ← (p.get pc).join
  b.ops[i]?

/-- Consume the chosen edges, including jumps. Missing blocks, aborts,
and missing arms all fail. -/
def path (p : Index) (choose : Nat → Choice) : Nat → Nat → Option (List Nat)
  | 0, pc => some [pc]
  | n+1, pc => do
    let b ← (p.get pc).join
    let branch := match b.exit with
      | .jump _ => Choice.jump
      | _ => choose pc
    let next ← b.exit.edges.lookup branch
    return pc :: (← path p choose n next)

/-- Empty IFUNC exports return before taking any reference to argument 4. -/
theorem noExports :
    path (index fn_mark) (fun _ => .arm "true") 3 0 = some [0,1,2,14] ∧
    [0,1,2,14].map (fun i => fn_mark[i]?.join.map Block.ops) =
      [some [.assign "_6" "&(*_3) with_metadata(read _3.metadata)",
        .call "_5" "core::slice::{[T]}::is_empty<'134, bald_input_types::InputSymbolId>(move _6)"],
        some [],some [.assign "_0" "()"],some []] ∧
    fn_mark[14]?.join.map Block.exit = some .ret :=
  ⟨rfl,rfl,rfl⟩

theorem noRanks :
    path (index fn_ranks) (fun _ => .arm "false") 3 0 = some [0,24,25,26] ∧
    site (index fn_ranks) 0 0 = some (.assign "_7" "copy _3") ∧
    site (index fn_ranks) 24 0 = some (.assign "_0" "core::option::Option::None {  }") ∧
    fn_ranks[26]?.join.map Block.exit = some .ret :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Some longest, short GOT list, GNU, no ranks, non-shared x86-64,
both canonical tests empty, separate direct addresses, no descriptors,
empty direct set. Ends immediately after retain_direct. -/
def choices : Nat → Choice
  | 118 => .arm "core::option::Option::Some"
  | 172 | 206 => .other
  | 214 | 218 | 269 | 280 | 283 => .arm "true"
  | _ => .arm "false"

theorem route : path (index fn_collect) choices 62 113 =
    some [113,114,115,116,117,118,119,120,121,122,135,136,137,138,139,
      140,141,161,162,163,164,165,166,167,168,169,170,171,172,176,
      187,188,195,196,197,198,199,200,201,202,203,204,205,206,209,
      210,213,214,215,216,217,218,219,268,269,270,280,281,282,283,
      284,292,293] := by
  simp only [fn_collect,append]
  rfl

/-- Overflow checks change temporary numbers, with the same block
indices. Pin all alternatives to one mode discriminator. -/
def checked : Bool :=
  decide (site (index fn_collect) 113 0 = some (.assign "_115" "copy _56"))

/-- From per_file_got and the two defaults to the mutable arguments. -/
theorem inputs :
    site (index fn_collect) 40 8 = some (.assign "_52" "move _11.per_file_got") ∧
    site (index fn_collect) 113 0 = some (if checked then
      .assign "_115" "copy _56"
      else .assign "_114" "copy _56") ∧
    site (index fn_collect) 113 1 = some (if checked then
      .assign "_116" "copy _81"
      else .assign "_115" "copy _80") ∧
    site (index fn_collect) 113 2 = some (if checked then
      .assign "_117" "copy _101"
      else .assign "_116" "copy _100") ∧
    site (index fn_collect) 113 3 = some (if checked then
      .assign "_118" "copy _97"
      else .assign "_117" "copy _96") ∧
    site (index fn_collect) 113 4 = some (if checked then
      .assign "_114" "bald_layout_ifunc_aliases::stubs::Uses { lld: move _115, gnu_canonical: move _116, separate_direct: move _117, descriptor_direct: move _118 }"
      else .assign "_113" "bald_layout_ifunc_aliases::stubs::Uses { lld: move _114, gnu_canonical: move _115, separate_direct: move _116, descriptor_direct: move _117 }") ∧
    site (index fn_collect) 113 5 = some (if checked then
      .call "_119" "bald_iplt_table::{impl core::default::Default for bald_iplt_table::IpltTable}::default()"
      else .call "_118" "bald_iplt_table::{impl core::default::Default for bald_iplt_table::IpltTable}::default()") ∧
    site (index fn_collect) 114 0 = some (if checked then
      .call "_120" "std::collections::hash::set::{impl core::default::Default for std::collections::hash::set::HashSet<T, S, alloc::alloc::Global>}::default<bald_got_key::GotTarget, rustc_hash::FxBuildHasher>[rustc_hash::{impl core::default::Default for rustc_hash::FxBuildHasher}]()"
      else .call "_119" "std::collections::hash::set::{impl core::default::Default for std::collections::hash::set::HashSet<T, S, alloc::alloc::Global>}::default<bald_got_key::GotTarget, rustc_hash::FxBuildHasher>[rustc_hash::{impl core::default::Default for rustc_hash::FxBuildHasher}]()") ∧
    site (index fn_collect) 115 0 = some (if checked then
      .assign "_128" "&_52"
      else .assign "_127" "&_52") ∧
    site (index fn_collect) 115 1 = some (if checked then
      .assign "_127" "&(*_128)"
      else .assign "_126" "&(*_127)") ∧
    site (index fn_collect) 115 2 = some (if checked then
      .call "_126" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'4578, bald_reloc_scan::ScanResult, alloc::alloc::Global>(move _127)"
      else .call "_125" "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref<'4578, bald_reloc_scan::ScanResult, alloc::alloc::Global>(move _126)") ∧
    site (index fn_collect) 116 0 = some (if checked then
      .assign "_125" "&(*_126) with_metadata(read _126.metadata)"
      else .assign "_124" "&(*_125) with_metadata(read _125.metadata)") ∧
    site (index fn_collect) 116 5 = some (if checked then
      .assign "_133" "copy _114"
      else .assign "_132" "copy _113") ∧
    site (index fn_collect) 117 1 = some (if checked then
      .assign "_139" "&mut _119"
      else .assign "_138" "&mut _118") ∧
    site (index fn_collect) 117 2 = some (if checked then
      .assign "_138" "&two-phase-mut (*_139)"
      else .assign "_137" "&two-phase-mut (*_138)") ∧
    site (index fn_collect) 117 3 = some (if checked then
      .assign "_141" "&mut _120"
      else .assign "_140" "&mut _119") ∧
    site (index fn_collect) 117 4 = some (if checked then
      .assign "_140" "&two-phase-mut (*_141)"
      else .assign "_139" "&two-phase-mut (*_140)") ∧
    site (index fn_collect) 117 5 = some (if checked then
      .call "_124" "bald_layout_ifunc_aliases::stubs::gather<'4621, '4622, '4623, '4624, '4625, '4626, '4627, '4628, '4629>(move _125, move _129, move _133, move _134, move _138, move _140)"
      else .call "_123" "bald_layout_ifunc_aliases::stubs::gather<'4621, '4622, '4623, '4624, '4625, '4626, '4627, '4628, '4629>(move _124, move _128, move _132, move _133, move _137, move _139)") ∧
    site (index fn_collect) 120 1 = some (if checked then
      .assign "_151" "&mut _119"
      else .assign "_150" "&mut _118") ∧
    site (index fn_collect) 120 2 = some (if checked then
      .assign "_150" "&two-phase-mut (*_151)"
      else .assign "_149" "&two-phase-mut (*_150)") ∧
    site (index fn_collect) 120 3 = some (if checked then
      .call "_142" "bald_layout_ifunc_aliases::exported::mark_words<'4689, '4690, '4691, '4692, '4693, '4694, '4695>(move _143, move _144, move _146, move _150)"
      else .call "_141" "bald_layout_ifunc_aliases::exported::mark_words<'4689, '4690, '4691, '4692, '4693, '4694, '4695>(move _142, move _143, move _145, move _149)") :=
  by
    simp only [checked,fn_collect,append]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Both canonical tests and the direct test precede the final borrow. -/
theorem retained :
    site (index fn_collect) 161 2 = some (if checked then
      .assign "_211" "copy _56"
      else .assign "_210" "copy _56") ∧
    site (index fn_collect) 206 0 = some (if checked then
      .assign "_288" "&_188"
      else .assign "_287" "&_187") ∧
    site (index fn_collect) 210 0 = some (if checked then
      .assign "_294" "copy _56"
      else .assign "_293" "copy _56") ∧
    site (index fn_collect) 217 0 = some (if checked then
      .assign "_306" "&_119.canonical"
      else .assign "_305" "&_118.canonical") ∧
    site (index fn_collect) 217 1 = some (if checked then
      .call "_305" "std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::is_empty<'8294, bald_got_key::GotTarget, rustc_hash::FxBuildHasher, alloc::alloc::Global>(move _306)"
      else .call "_304" "std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::is_empty<'8294, bald_got_key::GotTarget, rustc_hash::FxBuildHasher, alloc::alloc::Global>(move _305)") ∧
    site (index fn_collect) 268 0 = some (if checked then
      .assign "_378" "&_119.canonical"
      else .assign "_377" "&_118.canonical") ∧
    site (index fn_collect) 268 1 = some (if checked then
      .call "_377" "std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::is_empty<'8297, bald_got_key::GotTarget, rustc_hash::FxBuildHasher, alloc::alloc::Global>(move _378)"
      else .call "_376" "std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::is_empty<'8297, bald_got_key::GotTarget, rustc_hash::FxBuildHasher, alloc::alloc::Global>(move _377)") ∧
    site (index fn_collect) 280 0 = some (if checked then
      .assign "_400" "copy _101"
      else .assign "_399" "copy _100") ∧
    site (index fn_collect) 281 0 = some (if checked then
      .assign "_401" "copy _97"
      else .assign "_400" "copy _96") ∧
    site (index fn_collect) 282 0 = some (if checked then
      .assign "_403" "&_120"
      else .assign "_402" "&_119") ∧
    site (index fn_collect) 282 1 = some (if checked then
      .call "_402" "std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::is_empty<'8383, bald_got_key::GotTarget, rustc_hash::FxBuildHasher, alloc::alloc::Global>(move _403)"
      else .call "_401" "std::collections::hash::set::{std::collections::hash::set::HashSet<T, S, A>}::is_empty<'8383, bald_got_key::GotTarget, rustc_hash::FxBuildHasher, alloc::alloc::Global>(move _402)") ∧
    site (index fn_collect) 292 0 = some (if checked then
      .assign "_438" "&mut _119"
      else .assign "_437" "&mut _118") ∧
    site (index fn_collect) 292 1 = some (if checked then
      .assign "_437" "&two-phase-mut (*_438)"
      else .assign "_436" "&two-phase-mut (*_437)") ∧
    site (index fn_collect) 292 2 = some (if checked then
      .assign "_439" "move _120"
      else .assign "_438" "move _119") ∧
    site (index fn_collect) 292 3 = some (if checked then
      .call "_436" "bald_layout_ifunc_aliases::retain_direct<'8410>(move _437, move _439)"
      else .call "_435" "bald_layout_ifunc_aliases::retain_direct<'8410>(move _436, move _438)") ∧
    site (index fn_collect) 533 11 = some (if checked then
      .assign "_835" "move _119"
      else .assign "_834" "move _118") ∧
    site (index fn_collect) 533 20 = some (if checked then
      .assign "_823" "bald_layout_dyn_inputs::inputs::DynamicInputs { gnu_hidden_calls: move _824, direct_sites: move _825, exports: move _826, dso_name_globals: move _827, library_exports: move _828, export_node: move _829, explicit_ver: move _830, preemptible: move _831, global_flags: move _832, got: move _833, gnu_relaxed_got: move _834, iplt: move _835, import_flags: move _836, import_order: move _837, naked_dynamic_imports: move _838, abs64_sites: move _839, auth_data_sites: move _840, has_pc_relative_imports: move _841, notoc_plt: move _842, toc_base: move _843 }"
      else .assign "_822" "bald_layout_dyn_inputs::inputs::DynamicInputs { gnu_hidden_calls: move _823, direct_sites: move _824, exports: move _825, dso_name_globals: move _826, library_exports: move _827, export_node: move _828, explicit_ver: move _829, preemptible: move _830, global_flags: move _831, got: move _832, gnu_relaxed_got: move _833, iplt: move _834, import_flags: move _835, import_order: move _836, naked_dynamic_imports: move _837, abs64_sites: move _838, auth_data_sites: move _839, has_pc_relative_imports: move _840, notoc_plt: move _841, toc_base: move _842 }") ∧
    site (index fn_collect) 549 0 = some (if checked then
      .assign "_0" "core::result::Result::Ok { _0: move _823 }"
      else .assign "_0" "core::result::Result::Ok { _0: move _822 }") :=
  by
    simp only [checked,fn_collect,append]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The returned iplt is borrowed in argument 2. The result is copied to field 7. -/
theorem configured :
    site (index fn_shape) 14 7 = some (.call "_52" "bald_layout_dyn_inputs::inputs::collect<'1631, '1632, '1633, '1634, '1635, '1636, '1637, '1638, '1639, '1640, '1641, '1642>(move _53, move _54, move _55, move _56, move _59, move _60, move _63, move _64)") ∧
    site (index fn_shape) 15 0 = some (.call "_51" "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<bald_layout_dyn_inputs::inputs::DynamicInputs, anyhow::Error>(move _52)") ∧
    site (index fn_shape) 17 0 = some (.assign "_67" "move (_51 as variant core::ops::control_flow::ControlFlow::Continue)._0") ∧
    site (index fn_shape) 17 1 = some (.assign "_50" "move _67") ∧
    site (index fn_shape) 18 11 = some (.assign "_41" "move _50.iplt") ∧
    site (index fn_shape) 565 0 = some (if checked then
      .assign "_865" "&two-phase-mut (*_5)"
      else .assign "_857" "&two-phase-mut (*_5)") ∧
    site (index fn_shape) 565 1 = some (if checked then
      .assign "_867" "&_41"
      else .assign "_859" "&_41") ∧
    site (index fn_shape) 565 2 = some (if checked then
      .assign "_866" "&(*_867)"
      else .assign "_858" "&(*_859)") ∧
    site (index fn_shape) 566 0 = some (if checked then
      .call "_864" "bald_layout_dyn_got::configure_ifunc_sections<'6881, '6882>(move _865, move _866, move _868, move _869, move _870, move _873, move _874, move _875, move _876)"
      else .call "_856" "bald_layout_dyn_got::configure_ifunc_sections<'6881, '6882>(move _857, move _858, move _860, move _861, move _862, move _865, move _866, move _867, move _868)") ∧
    site (index fn_shape) 721 3 = some (if checked then
      .assign "_1088" "copy _864"
      else .assign "_1075" "copy _856") ∧
    site (index fn_shape) 722 3 = some (if checked then
      .assign "_1078" "bald_layout_dyn::DynShape { provide_overrides: move _1079, got: move _1080, iplt: move _1082, abs64_sites: move _1083, auth_data_sites: move _1085, global_flags: move _1086, dyn_info: move _1087, ifunc_sections: move _1088, eh: move _1089, eh_sec: move _1090, eh_hdr_sec: move _1091, got_sec: move _1092 }"
      else .assign "_1065" "bald_layout_dyn::DynShape { provide_overrides: move _1066, got: move _1067, iplt: move _1069, abs64_sites: move _1070, auth_data_sites: move _1072, global_flags: move _1073, dyn_info: move _1074, ifunc_sections: move _1075, eh: move _1076, eh_sec: move _1077, eh_hdr_sec: move _1078, got_sec: move _1079 }") ∧
    site (index fn_shape) 730 0 = some (if checked then
      .assign "_0" "core::result::Result::Ok { _0: move _1078 }"
      else .assign "_0" "core::result::Result::Ok { _0: move _1065 }") :=
  by
    simp only [checked,fn_collect,fn_shape,append]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Argument 6 is the DynShape. Move the synthetic record into PreparedLayout. -/
theorem prepared :
    site (index fn_prepare) 133 6 = some (.assign "_188" "copy _6.7") ∧
    site (index fn_prepare) 1119 3 = some (if checked then
      .assign "_1966" "copy _188"
      else .assign "_1948" "copy _188") ∧
    site (index fn_prepare) 1119 16 = some (if checked then
      .assign "_1958" "bald_layout_types::SyntheticLayout { got: move _1964, got_sec: move _1972, got_addr: move _1973, ppc64_toc: const 0u64, ppc64_tocs: move _1959, ppc64_save_restore: move _1960, got_base: move _1974, got_addr_off_global: move _1961, eh: move _1967, eh_sec: move _1969, eh_hdr_sec: move _1970, interp_phdr: move _1971, iplt: move _1965, iplt_addr: move _1975, igot_addr: move _1976, iplt_resolvers: move _1962, ifunc_sections: move _1966, tls: move _1977, tp_addr: move _1978, gp_addr: move _1963 }"
      else .assign "_1940" "bald_layout_types::SyntheticLayout { got: move _1946, got_sec: move _1954, got_addr: move _1955, ppc64_toc: const 0u64, ppc64_tocs: move _1941, ppc64_save_restore: move _1942, got_base: move _1956, got_addr_off_global: move _1943, eh: move _1949, eh_sec: move _1951, eh_hdr_sec: move _1952, interp_phdr: move _1953, iplt: move _1947, iplt_addr: move _1957, igot_addr: move _1958, iplt_resolvers: move _1944, ifunc_sections: move _1948, tls: move _1959, tp_addr: move _1960, gp_addr: move _1945 }") ∧
    site (index fn_prepare) 1130 1 = some (if checked then
      .assign "_1921" "bald_layout_assign_state::PreparedLayout { sections: move _1922, metadata: move _1953, synthetic: move _1958, abs64_sites: move _1954, auth_data_sites: move _1955, global_flags: move _1956, dyn_info: move _1957, image: move _1979, script: move _1996 }"
      else .assign "_1903" "bald_layout_assign_state::PreparedLayout { sections: move _1904, metadata: move _1935, synthetic: move _1940, abs64_sites: move _1936, auth_data_sites: move _1937, global_flags: move _1938, dyn_info: move _1939, image: move _1961, script: move _1978 }") ∧
    site (index fn_prepare) 1144 1 = some (if checked then
      .assign "_1920" "bald_layout_assign_state::Prepared { layout: move _1921, symbols: move _1997, emit_reloc_secs: move _2007 }"
      else .assign "_1902" "bald_layout_assign_state::Prepared { layout: move _1903, symbols: move _1979, emit_reloc_secs: move _1989 }") ∧
    site (index fn_prepare) 1147 0 = some (if checked then
      .assign "_0" "core::result::Result::Ok { _0: move _1920 }"
      else .assign "_0" "core::result::Result::Ok { _0: move _1902 }") :=
  by
    simp only [checked,fn_collect,fn_prepare,append]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Keep ifunc_sections when replacing fields in the synthetic record. -/
theorem delivered :
    site (index fn_finish) 0 7 = some (.assign "_10" "move _2.prepared") ∧
    site (index fn_finish) 0 20 = some (.assign "_23" "move _10.synthetic") ∧
    site (index fn_finish) 206 5 = some (.assign "_341" "bald_layout_types::SyntheticLayout { got: move _23.got, got_sec: copy _23.got_sec, got_addr: copy _23.got_addr, ppc64_toc: move _342, ppc64_tocs: move _23.ppc64_tocs, ppc64_save_restore: move _343, got_base: copy _23.got_base, got_addr_off_global: move _344, eh: move _23.eh, eh_sec: copy _23.eh_sec, eh_hdr_sec: copy _23.eh_hdr_sec, interp_phdr: copy _23.interp_phdr, iplt: move _23.iplt, iplt_addr: copy _23.iplt_addr, igot_addr: copy _23.igot_addr, iplt_resolvers: move _345, ifunc_sections: copy _23.ifunc_sections, tls: copy _23.tls, tp_addr: copy _23.tp_addr, gp_addr: move _346 }") ∧
    site (index fn_finish) 237 0 = some (.assign "_285" "bald_layout_types::Layout { target: move _286, script: move _332, sections: move _339, synthetic: move _341, dynamic: move _347, relocations: move _357, image: move _370, symbols: move _394, metadata: move _399, warnings: move _400 }") ∧
    site (index fn_finish) 246 0 = some (.assign "_0" "core::result::Result::Ok { _0: move _285 }") :=
  by
    simp only [fn_finish,append]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms noExports
#print axioms noRanks
#print axioms route
#print axioms inputs
#print axioms retained
#print axioms configured
#print axioms prepared
#print axioms delivered
end LinkReference.Equivalence.DriverNoIPLT.Stores
