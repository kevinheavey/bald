"""PcCombine's non-prescanned path, through construction of PreDedupN.

The pins cover complete typed MIR bodies including the cold and cleanup
blocks. The operand checks follow the empty path through the Small tag.
The iterator bodies for individual files or sections are never invoked.
"""
import hashlib
import re

from proof_mir import check


POLICY = "merge::<impl at crates/bald-performance-policy/src/merge.rs:34:1: 34:17>::"
IDS = "<impl at crates/bald-layout-bin-merge-core/src/lib.rs:35:1: 35:18>::range"


def body(source, name):
    start = "const merge::PRODUCTION: MergePolicy = " if name == "PRODUCTION" else "fn " + re.escape(name) + r"\("
    result, = re.findall("^" + start + r".*?^\}", source, re.M | re.S)
    return result


def ordered(text, *parts):
    at = 0
    for part in parts:
        found = text.find(part, at)
        check(found >= 0, f"PcCombine scan expected {part}")
        at = found + len(part)


def pin(expected, *bodies):
    actual = hashlib.sha256("\n".join(bodies).encode()).hexdigest()
    check(actual == expected, f"PcCombine scan MIR drift in {bodies[0].splitlines()[0]}: {actual}")


def production(policy):
    value = body(policy, "PRODUCTION")
    large, candidate, whole = [body(policy, POLICY + n) for n in ("large_shards", "whole_dedup_candidate", "whole_dedup")]
    ordered(value, "_1 = Shl(const 8_u64, const 20_i32);", "_4 = Shl(const 1_u64, const 20_i32);",
            "large_shards_min_bytes: move _1", "whole_dedup_min_sections: const 256_usize, whole_dedup_max_bytes: move _4")
    ordered(large, "_3 = copy (_1.0: u64);", "_0 = Ge(copy _2, move _3);")
    ordered(candidate, "_3 = copy (_1.3: usize);", "_0 = Ge(copy _2, move _3);")
    ordered(whole, "_5 = copy (_1.3: usize);", "_4 = Ge(copy _2, move _5);", "[0: bb2, otherwise: bb1]",
            "_6 = copy (_1.4: u64);", "_0 = Le(copy _3, move _6);", "bb2: {", "_0 = const false;")
    pin("b7fe8edf106c1ab0127869d3844791480147f0587ad22bd7a7369696b2d37e4a", value, large, candidate, whole)


def representatives(core, checked):
    ids = body(core, IDS)
    ordered(ids, "<impl u32>::MAX as usize", "_2 = Le(copy _1, move _3);", "[0: bb2, otherwise: bb1]",
            "_7 = copy _1 as u64")
    if checked:
        ordered(ids, "_8 = AddWithOverflow(copy _7, const 1_u64);", "assert(!move (_8.1: bool)",
                "success: bb4", "bb4: {", "_6 = move (_8.0: u64);")
    else:
        ordered(ids, "_6 = Add(move _7, const 1_u64);")
    ordered(ids, "Range::<u64> { start: const 1_u64, end: copy _6 }", "as Iterator>::map::<MergeInputId,")
    pin("b17b51cfc5e59c8aa96712a065b699841015568cc2000decfd50546cb4f9936a" if checked else
        "641f4d6be3cc2cb9e05d1723e4ead04f21a2462048adf8692a3f3954fd1d2ba3", ids)


def dispatch(scan, policy, checked):
    small = body(policy, POLICY + "second_hash_for_small")
    d = 0 if checked else 2
    ordered(small, "_7 = Shl(const 1_u64, const 20_i32);", f"_{12-d} = copy (_1.5: usize);",
            "MulWithOverflow(const 96_u64" if checked else "Mul(const 96_u64",
            f"Range::<u64> {{ start: move _7, end: move _{10-d} }}", "_5 = &_6;",
            f"_{14 if checked else 11} = &_2;", "Range::<u64>::contains::<u64>(move _5,",
            f"switchInt(move _4) -> [0: bb{5-d}, otherwise: bb{4-d}]", f"bb{5-d}: {{",
            "_0 = const false;", f"goto -> bb{7-d};")
    pin("87a287cccd11eb1cf36999ea677d099cc362f162eebd40e381c34d86de062d33" if checked else
        "96fa330564b86f68ca645b2fddc50e9ceafe908509ddf15fbf978c3c0f3a2a07", small)
    call, capacity, sizes, member, sections = [body(scan, n) for n in (
        "scan_merge_sections_dispatch", "validate_merge_id_capacity", "merge_input_bytes",
        "has_extracted_member", "scan_merge_sections")]
    ordered(capacity, "<impl u32>::MAX as usize", "_2 = Gt(copy _1, move _3);",
            "[0: bb3, otherwise: bb1]", "bb3: {", "::Ok(const ());")
    ordered(sizes, "[InputSectionId]>::iter(copy _2)", "files: copy _1", "as Iterator>::map::<u64,",
            "(move _4, move _5)", "as Iterator>::sum::<u64>(move _3)")
    ordered(member, "[InputSectionId]>::iter(copy _2)", "_3 = &mut _4;", "files: copy _1",
            "as Iterator>::any::<", "(move _3, move _5)")
    prepared = body(scan, "scan_merge_sections_dispatch::{closure#2}")
    scan_one = body(scan, "scan_merge_sections::{closure#1}")
    mapped = body(scan, "scan_merge_sections::{closure#2}")
    # The ordinary Small path supplies no prepared sections. Match the same
    # closure type in the tuple, the generic call and the callback definition.
    empty = "{closure@crates/bald-layout-bin-merge-scan/src/lib.rs:773:61: 773:64}"
    ordered(prepared, "_1: &" + empty, "bb0: {", "_0 = Option::<(ScanSec<'_, 17>, bool, bool)>::None;", "return;")
    ordered(call, "_9 = PtrMetadata(copy _5);", "_8 = validate_merge_id_capacity(move _9)",
            "_7 = <Result<(), anyhow::Error> as Try>::branch(move _8)", "_10 = discriminant(_7);",
            "switchInt(move _10) -> [0: bb4, 1: bb5", "bb4: {", "_12 = const bald_performance_policy::merge::PRODUCTION;",
            "_13 = merge_input_bytes(copy _4, copy _5)", "_14 = MergePolicy::large_shards(copy _12, copy _13)",
            "switchInt(move _14) -> [0: bb8, otherwise: bb10]", "bb8: {", "_15 = has_extracted_member(copy _4, copy _5)",
            "switchInt(move _15) -> [0: bb13, otherwise: bb10]", "bb13: {",
            "_20 = &_13;", "merge_inputs: copy _5, files: copy _4, bytes: move _20",
            "_23 = MergePolicy::second_hash_for_small::<", ">(copy _12, copy _13, copy _19) -> [return: bb14",
            "bb14: {", f"_22 = (move _23, const ZeroSized: {empty});",
            f"_21 = scan_merge_sections::<'_, 16, 17, {empty}>"
            "(copy _1, copy _2, copy _3, copy _4, copy _5, copy _6, move _22) -> [return: bb15",
            "bb15: {", "_0 = Result::<ScannedSections<'_, 17>, anyhow::Error>::map::<",
            "(move _21, ScannedSectionsAny::<'_>::Small) -> [return: bb16", "bb16: {", "return;")
    ordered(sections, "_8 = copy (_7.0: bool);", "_9 = move (_7.1: impl Fn(InputSectionId)",
            "_11 = PtrMetadata(copy _5);",
            "_10 = MergePolicy::whole_dedup_candidate(const bald_performance_policy::merge::PRODUCTION, move _11)",
            "switchInt(copy _10) -> [0: bb3, otherwise: bb2]", "bb3: {", "_12 = const 0_u64;",
            "_15 = PtrMetadata(copy _5);", "_16 = copy _12;",
            "_14 = MergePolicy::whole_dedup(const bald_performance_policy::merge::PRODUCTION, move _15, move _16)",
            "switchInt(move _14) -> [0: bb7, otherwise: bb6]", "bb7: {", "_13 = const false;",
            "bb10: {", "_20 = Records::<'_>::new::<OFFSETS>(copy _1, copy _3, copy _4, copy _5)",
            "bb11: {", "_22 = &_9;", "_23 = &_20;", "_24 = &_8;", "_21 = {closure@",
            "prepared: move _22, storage: copy _2, records: move _23, files: copy _4, hash2: move _24",
            "_25 = copy _13;", "switchInt(move _25) -> [0: bb12, otherwise: bb22]", "bb12: {",
            "_30 = Par::iter::<'_, [InputSectionId]>(copy _1, copy _5)",
            "_32 = &_21;", "_31 = {closure@", "scan: move _32",
            "_29 = ", "as ParIteratorExt>::map_par::<", "(move _30, move _31)", "_28 = par_collect_ok::<",
            "(copy _1, move _29)", "_27 = ", "as Try>::branch(move _28)", "_33 = discriminant(_27);",
            "switchInt(move _33) -> [0: bb18, 1: bb19", "bb18: {", "_35 = move ((_27 as Continue).0:",
            "_26 = move _35;", "_37 = move _26;", "_40 = PtrMetadata(copy _5);", "_39 = MergeInputId::range(move _40)",
            "_38 = ", "collect::<Vec<MergeInputId>>(move _39)", "_41 = Option::<", ">::None;",
            "_36 = ScannedSections::<'_, OFFSETS> { sections: move _37, representatives: move _38, estimates: move _41 };",
            "_0 = Result::<ScannedSections<'_, OFFSETS>, anyhow::Error>::Ok(move _36);", "goto -> bb54;",
            "bb54: {", "goto -> bb55;", "bb55: {", "drop(_20) -> [return: bb56", "bb56: {",
            "drop(_9) -> [return: bb57", "bb57: {", "return;")
    ordered(mapped, "_4 = copy (*_3);", "_6 = no_retag copy ((*_1).0:", "_5 = (copy _2, copy _4);",
            "as Fn<(&Par, InputSectionId)>>::call(copy _6, move _5)")
    ordered(scan_one, "_17 = no_retag copy ((*_1).0:", "_5 = (copy _3,);", "_4 = ",
            "as Fn<(InputSectionId,)>>::call(copy _17, move _5)", "_6 = discriminant(_4);",
            "switchInt(move _6) -> [1: bb2, 0: bb3", "bb3: {", "_9 = InputSectionId::file(copy _3)",
            "_14 = InputSectionId::section(copy _3)", "_23 = no_retag copy ((*_1).4: &bool);", "_16 = copy (*_23);",
            "_0 = scan_merge_section_obj::<SHARDS, OFFSETS>(copy _2, copy _18, move _10, copy _22, move _14, move _15, move _16)")
    pin("68203453ebccfea7be1cc2f763448d10d678897596dddd75acd670e602b8e388",
        call, capacity, sizes, member, sections, prepared, scan_one, mapped)


def record(dedup):
    call, strip, hashed, project = [body(dedup, n) for n in (
        "record_and_dedup", "record_and_strip", "record_and_strip::{closure#1}", "record_and_strip::{closure#2}")]
    ordered(call, "_8 = discriminant(_6);", "switchInt(move _8) -> [0: bb3, 1: bb2", "bb3: {",
            "_9 = move ((_6 as Small).0: bald_layout_bin_merge_core::ScannedSections<'_, 17>);",
            "_10 = record_and_strip::<17>(copy _3, copy _4, copy _5, copy _9)",
            "_13 = dedup_frags::<16, 17>(copy _1, copy _2, copy _4, copy _5, copy _10, copy _7)",
            "_12 = <Result<PreDedupN<'_, 17>, anyhow::Error> as Try>::branch(move _13)",
            "_14 = discriminant(_12);", "switchInt(move _14) -> [0: bb7, 1: bb8", "bb7: {",
            "_16 = move ((_12 as Continue).0: PreDedupN<'_, 17>);", "_11 = PreDedup::<'_>::Small(copy _16);",
            "_0 = Result::<PreDedup<'_>, anyhow::Error>::Ok(move _11);", "goto -> bb14;", "bb14: {", "return;")
    ordered(strip, "_8 = ", "[InputSectionId]>::iter(copy _3)", "_11 = &(_4.0:", "_10 = ", "deref(move _11)",
            "_9 = ", "iter(copy _10)", "_7 = ", "as Iterator>::zip::<", "(move _8, move _9)",
            "files: copy _2", "_6 = ", "as Iterator>::map::<", "(move _7, move _12)",
            "record_mergescan_batch::<", "(copy _1, move _6)", "_17 = &(_4.0:", "deref(move _17)",
            "iter(copy _16)", "_14 = &mut _15;", "_13 = ", "as Iterator>::all::<", "(move _14,",
            "_21 = move (_4.0:", "_20 = ", "into_iter(move _21)", "_19 = ", "as Iterator>::map::<",
            "(move _20,", "_18 = ", "as Iterator>::collect::<", "(move _19)", "_22 = move (_4.1:",
            "_23 = move (_4.2:", "sections: move _18, representatives: move _22, estimates: move _23, hashed2: move _13")
    ordered(hashed, "_0 = copy ((*_2).2: bool);")
    ordered(project, "_0 = copy (_2.0: bald_layout_bin_merge_core::ScanSec<'_, OFFSETS>);")
    pin("a633eba3f6e2f2a681415f62fe62096ed27a444d74ef541433ef5b865dbb4367", call, strip, hashed, project)


def limits(policy, core, checked):
    long = body(policy, POLICY + "long_compare")
    ordered(body(policy, "PRODUCTION"), "long_compare_min_fragments: const 65536_usize")
    ordered(long, "_5 = copy (_1.5: usize);", "_4 = Ge(copy _2, move _5);",
            "[0: bb2, otherwise: bb1]", "_0 = Not(copy _3);", "bb2: {", "_0 = const false;")
    pin("5214a2238d930492c214465cfc614a51b55f0d0f1f276d8cb3458b71df64857e", long)
    limit = body(core, "countable")
    ordered(limit, "_5 = copy _1 as u64", "_4 = core::num::<impl u64>::checked_mul(move _5, copy _3)",
            "[0: bb3, 1: bb4", "bb3: {", "_0 = const false;", "bb4: {", "_7 = copy ((_4 as Some).0: u64);",
            "_9 = Div(const core::num::<impl usize>::MAX, const 8_usize)", "Lt(copy _1, move _9)",
            "Shl(const 1_u64, const 62_i32)", "Lt(copy _7,", "Shl(const 1_u64, const 62_i32)", "_0 = Lt(copy _2,")
    pin("983beae3f83dd03a253139ea717ae6ee3b8e55585aef733edd0bbdde4b25066d" if checked else
        "c00290ce67991a303ffeca254c6349c3b7e0c14d4200fe45cbcf8b93f191da50", limit)


def fragments(dedup, checked):
    frags, tables, named, worker = [body(dedup, n) for n in (
        "dedup_frags", "number_tables", "dedup_named", "dedup_named::{closure#1}")]
    ordered(frags, "_11 = &(_5.0:", "deref(move _11)", "iter(copy _10)", "map::<usize,", "(move _9,",
            "collect::<Vec<usize>>(move _8)", "_16 = &(_5.1:", "deref(copy _16)", "_18 = &_7;", "deref(copy _18)",
            "_14 = merge_names(copy _1, copy _2, copy _3, copy _4, copy _6, copy _15, copy _17)",
            "as Try>::branch(move _14)", "[0: bb10, 1: bb11", "bb10: {", "_21 = move ((_13 as Continue).0:",
            "_12 = move _21;", "_22 = move _5;", "_23 = move _12;",
            "_0 = dedup_named::<SHARDS, OFFSETS>(copy _1, copy _2, move _22, move _23)")
    ordered(tables, "_2 = Vec::<FragTableId>::with_capacity", "_4 = Vec::<MergeInputId>::new()",
            "_7 = PtrMetadata(copy _1);", "Range::<usize> { start: const 0_usize, end: move _7 }",
            "into_iter(move _6)", "_8 = move _5;", "_10 = &mut _8;", "_9 = ", "next(copy _10)",
            "discriminant(_9)", "[0: bb8, 1: bb7", "bb8: {", "_31 = move _2;", "_32 = move _4;",
            "_0 = (move _31, move _32);")
    ordered(named, "_5 = move (_3.0:", "_6 = move (_3.1:", "_7 = move (_3.2:", "_8 = copy (_3.3:",
            "_11 = move (_4.2:", "_12 = move (_4.3:", "_13 = move (_4.4:", "_14 = move (_4.5:",
            "_16 = copy (_4.7:", "_17 = move (_4.8:", "_22 = &_6;", "deref(copy _22)",
            "_20 = number_tables(copy _21)", "_19 = move (_20.1:", "_28 = &_14;", "deref(move _28)",
            "iter(copy _27)", "sum::<usize>(move _26)", "_35 = &_13;", "max(move _32)",
            "unwrap_or(move _31, const 1_u64)", "countable(copy _25, copy _16, move _30)",
            "switchInt(move _29) -> [0: bb14, otherwise: bb13]", "bb13: {",
            "_38 = Ge(copy _25, const 65536_usize);")
    # The checked unique_heavy multiplication adds an overflow local.
    d = 0 if checked else 1
    ordered(named, "_39 = const false;", f"_{45-d} = copy _39;", f"switchInt(move _{45-d})",
             f"_{44-d} = const false;",
            f"_{44-d} = Eq(const SHARDS, const bald_layout_bin_merge_core::SMALL_MERGE_SHARDS);",
            f"_{43-d} = MergePolicy::long_compare(const bald_performance_policy::merge::PRODUCTION, copy _25, move _{44-d})",
            f"_{47-d} = const false;", f"_{52-d} = &_14;", f"_{61-d} = &_19;", f"_{63-d} = &_5;",
            f"result_starts::<OFFSETS>(copy _{60-d}, copy _{62-d})", ">::last(", ">::unwrap(", "hashed_words(", "exact_words(",
            "Range::<usize> { start: const 0_usize, end: const SHARDS }", "Par::into_iter::<",
            f"_{79-d} = &_{43-d};", f"_{83-d} = &_19;", f"_{87-d} = &_38;",
            f"long_compare: move _{79-d}", f"frag_table_sections: move _{83-d}", f"many_merge_frags: move _{87-d}",
            f"(move _{75-d}, move _{77-d})", f"(move _{74-d})", f"switchInt(copy _{43-d})",
            f"_{102-d} = &_19;", f"(copy _1, copy _{102-d})", f"enumerate(move _{101-d})",
            f"(move _{100-d}, move _{103-d})", f"(move _{99-d})", f"_{109-d} = move _{98-d};",
            f"_{113-d} = &_19;", f"len(move _{113-d})", f"from_elem::<bool>(const false, move _{112-d})",
            f"_{97-d} = (move _{109-d}, move _{110-d}, move _{111-d})")
    ordered(named, f"_{94-d} = move (_{97-d}.0:", f"_{96-d} = move (_{97-d}.2:",
            *(f"_{i-d} = move _{j};" for i, j in enumerate([5, 11, 12, 13, 17, 6, 18, 19], 146)),
            f"_{155-d} = move _{73-d};", f"_{145-d} = PreDedupN::<'_, OFFSETS>",
            f"frag_tables: copy _{94-d}", f"frag_table_sections: move _{153-d}",
            f"deferred: copy _{96-d}, shards: move _{155-d}, many_merge_frags: copy _38",
            f"_0 = Result::<PreDedupN<'_, OFFSETS>, anyhow::Error>::Ok(move _{145-d})")
    ordered(worker, "_88 = no_retag copy ((*_1).9: &bool);", "_38 = copy (*_88);",
            "_37 = __core::bool::<impl bool>::then::<", "(move _38, move _39)",
            "_90 = no_retag copy ((*_1).5:", "deref(copy _90)", "tables: copy _41, starts: copy _42",
            "_95 = no_retag copy ((*_1).1: &bool);", "_47 = copy (*_95);", "switchInt(move _47) -> [0: bb44,",
            "bb44: {", "_64 = move _37;", "_60 = ExactMerge::", "writes: move _64", "_70 = &mut _60;",
            "merge_shard::<ExactMerge<'_, '_>, OFFSETS>(copy _2, copy _40, copy _66, copy _68, copy _70)",
            "_46 = move (_60.3:", "_73 = move _46;", "_0 = ShardDedup::", "writes: move _73")
    pin("96760161f3dd37a28afc2d7f4e071b24a24fdc01f826ffcc4bc4e295fa59c320" if checked else
        "c2d920f8f1807dd511250d93a67a854a63a4062e8c46da8f261b191bd510f48d", frags, tables, named, worker)


READ_ALL = "<impl at crates/bald-layout-bin-merge-names/src/lib.rs:216:1: 216:34>::read_all"
GROUPS = "<impl at crates/bald-layout-bin-merge-names/src/lib.rs:259:10: 259:17>::default"


def names_path(names):
    size, = re.findall(r"^const NAME_CHUNK: usize = .*;$", names, re.M)
    check(size == "const NAME_CHUNK: usize = const 1024_usize;", size)
    build, read, join, initial = [body(names, n) for n in ("merge_names", READ_ALL, "join_chunks", GROUPS)]
    ordered(build, "_8 = PtrMetadata(copy _4);",
            "storage: copy _2, files: copy _3, merge_inputs: copy _4, naming: copy _5, representatives: copy _6",
            "fragments: copy _7", "_10 = std::vec::from_elem::<u64>(const 0_u64, copy _8)",
            "_11 = std::vec::from_elem::<&[u8]>(move _12, copy _8)",
            "_14 = std::vec::from_elem::<u32>(const 0_u32, copy _8)",
            "_19 = &mut _10;", "_21 = &mut _11;", "_23 = &mut _14;",
            "::read_all(copy _9, copy _1, copy _18, copy _20, copy _22)", "branch(move _17)",
            "[0: bb10, 1: bb11", "bb10: {", "_26 = move ((_16 as Continue).0:",
            "_15 = move _26;", "_30 = move _15;", "_29 = join_chunks(move _30)",
            "_27 = move (_29.0:", "_35 = &_14;", "(copy _1, copy _35)", "enumerate(move _34)",
            "(move _33, move _36)", "collect::<Vec<MergeNameId>>(move _32)",
            "_38 = move (_27.0:", "_39 = move (_27.1:", "_40 = move (_27.2:", "_41 = move (_27.3:",
            "_43 = copy (_27.5:", "names: copy _38, name_meta: copy _39, name_align: copy _40,",
            "representative_frags_by_name: copy _41", "representative_bytes: copy _43, sec_ni: copy _31",
            "_0 = Result::<MergeNames<'_>, anyhow::Error>::Ok(move _44);")
    ordered(read, "_10 = Par::chunks_mut::<u64>(copy _2, copy _3, const NAME_CHUNK)",
            "_11 = Par::chunks_mut::<&[u8]>(copy _2, copy _4, const NAME_CHUNK)",
            "_9 = ", ">::zip::<", "(move _10, move _11)",
            "_12 = Par::chunks_mut::<u32>(copy _2, copy _5, const NAME_CHUNK)",
            "_8 = ", ">::zip::<", "(move _9, move _12)", "enumerate(move _8)",
            "(move _7, move _13)", "_0 = ", ">::collect::<", "(move _6)")
    ordered(join, "_2 = <NameGroups<'_> as Default>::default()", "_3 = Vec::<Vec<MergeNameId>>::with_capacity",
            "_7 = move _1;", "into_iter(move _7)", "_8 = move _6;", "_10 = &mut _8;", "next(copy _10)",
            "[0: bb9, 1: bb8", "bb9: {", "drop(_8) -> [return: bb11", "bb11: {",
            "_17 = move _2;", "_18 = move _3;", "_0 = (move _17, move _18);")
    ordered(initial, *["as Default>::default()"] * 5, "_6 = <u64 as Default>::default()",
            "names: move _1, name_meta: move _2, name_align: move _3, representative_frags_by_name: move _4",
            "representative_bytes: move _6")
    pin("b2101bf8c5e78449f9a198791c136569e1b9efaada3198df799eeec0ff57c85f", build, read, join, initial)


def shards(shard, checked):
    starts, merge = body(shard, "result_starts"), body(shard, "merge_shard")
    d = 0 if checked else 1
    ordered(starts, "_5 = PtrMetadata(copy _1);", "Vec::<usize>::with_capacity(move _4)",
            f"_{7-d} = const 0_usize;", f"_{9-d} = &mut _3;", f"_{10-d} = copy _{7-d};",
            f"Vec::<usize>::push(move _{9-d}, move _{10-d})", "into_iter(copy _1)", f"next(copy _{14-d})",
            f"[0: bb{9-d}, 1: bb{8-d}", f"bb{9-d}: {{", "_0 = move _3;", "return;")
    ordered(merge, f"_{56-d} = no_retag copy (_2.0:", f"_8 = PtrMetadata(copy _{56-d});",
            "Range::<usize> { start: const 0_usize, end: move _8 }", "into_iter(move _7)",
            "_9 = move _6;", "_11 = &mut _9;", "next(copy _11)", "discriminant(_10)",
            "[0: bb6, 1: bb5", "bb6: {", "return;")
    pin("010bf0413f858deb9dad678bb172ad24d1b9005be1b3a0b242273c9ac61306a5" if checked else
        "1e9837a50fd85ec883fd729af1c4f6c6214d7e982e8f814910ea180aced9ccad", starts, merge)


def translate(scan, dedup, policy, checked, core, shard, names):
    production(policy)
    representatives(core, checked)
    dispatch(scan, policy, checked)
    record(dedup)
    limits(policy, core, checked)
    fragments(dedup, checked)
    names_path(names)
    shards(shard, checked)
    return """

/-- The small-merge path of scan_merge_sections_dispatch. False is the
Small tag. None leaves the projection, including any attempted access
to an individual section. Cache setup and recording are erased and we
use the empty iterator laws of par_collect_ok and the standard range iterator. -/
private def scanDispatch {I : Type} (inputs : List I) :
    Option (Bool × List (Unit × Bool × Bool) × List Nat × Option Unit) := do
  if inputs.length > 4294967295 then return ← none
  let sizes ← inputs.mapM (fun _ => none : I → Option Nat)
  let bytes := sizes.sum
  if bytes ≥ 8 * 2^20 then return ← none
  let extracted ← inputs.mapM (fun _ => none : I → Option Bool)
  if extracted.any id then return ← none
  let total := if inputs.length ≥ 256 then bytes else 0
  if inputs.length ≥ 256 && total ≤ 2^20 then return ← none
  let sections ← inputs.mapM (fun _ => none : I → Option (Unit × Bool × Bool))
  if inputs.length > 4294967295 then return ← none
  return (false,sections,List.range' 1 (inputs.length+1-1),none)

/-- record_and_strip forwards representatives and estimates and tests
all second-hash bits. First expose the call to dedup_frags::<16,17> with
the context fixed. The empty specialization below supplies its body. -/
def recordSmall {I D : Type} (xs : List I)
    (dedup : List Unit → List Nat → Option Unit → Bool → Option D) : Option (Bool × D) := do
  let (large,sections,reps,estimates) ← scanDispatch xs
  if large then return ← none
  let batch := xs.zip sections
  if !batch.isEmpty then return ← none
  let hashed2 := sections.all (fun s => s.2.2)
  let scans := sections.map Prod.fst
  let d ← dedup scans reps estimates hashed2
  return (false,d)

theorem scan_call {I D : Type} (dedup : List Unit → List Nat → Option Unit → Bool → Option D) :
    recordSmall ([] : List I) dedup = (dedup [] [] none true).map (fun d => (false,d)) := by
  change (do let d ← dedup [] [] none true; pure (false,d)) = _
  cases dedup [] [] none true <;> rfl

#print axioms scan_call

/-- Project merge_names' three zipped chunks and the join loop. Each
populated chunk or remap would require operations outside this path. -/
private structure Joined where
  names : List Unit
  metadata : List Unit
  aligns : List Nat
  fragments : List Nat
  bytes : Nat
  secNi : List Nat

private def mergeNames (count : Nat) : Option Joined := do
  let chunks := (count + 1023) / 1024
  let found ← exhausted (List.range chunks) ([] : List Unit)
  let grouped ← exhausted found (Joined.mk [] [] [] [] 0 [])
  let ids ← exhausted (List.replicate count 0) ([] : List Nat)
  return { grouped with secNi := ids }

/-- In the exact path each closure owns a fresh Option of writes.
Its only mutable borrow goes to merge_shard's loop over the table
owners. With no iterations the option returned is the one from then. -/
private def exactShard (owners : List Nat) (many : Bool) (_shard : Nat) :
    Option (Option (List Unit)) :=
  let writes := if many then some [] else none
  exhausted (List.range owners.length) writes

/-- Project dedup_frags through dedup_named. The two table-numbering
vectors start empty, result_starts pushes zero before its first read,
and the mapped range of shard indices remains live even with no inputs.
Allocations and the empty collect identities are assumed successful. -/
private def dedupFrags (count : Nat) (scans : List Unit) (reps : List Nat)
    (estimates : Option Unit) (hashed2 : Bool) : Option Dedup := do
  let _ ← exhausted scans ([] : List Nat)
  let g ← mergeNames count
  let owners ← exhausted (List.range reps.length) ([] : List Nat)
  let frags := g.fragments.sum
  let align := g.aligns.max?.getD 1
  if !(frags < (2^64-1)/8 && frags * align < 2^62 && g.bytes < 2^62) then return ← none
  let many := decide (frags ≥ 65536)
  let heavy := many && g.bytes ≥ frags * 96
  let long := frags ≥ 65536 && !(heavy && !hashed2)
  if long || estimates.isSome then return ← none
  let _ ← exhausted g.fragments ([] : List Nat)
  let starts ← exhausted owners [0]
  let _ ← starts.getLast?
  let shards ← (List.range 16).mapM (exactShard owners many)
  let tables ← exhausted owners ([] : List Unit)
  return ⟨g.names,g.metadata,g.aligns,g.secNi,reps,tables,owners,
    List.replicate owners.length false,shards,many⟩

def scan_dedup {I : Type} (xs : List I) : Option (Bool × Dedup) :=
  recordSmall xs (dedupFrags xs.length)

theorem dedup_empty {I : Type} :
    scan_dedup ([] : List I) = some (false,emptyDedup 16) := by
  simp [scan_dedup,scan_call,dedupFrags,mergeNames,exhausted]
  rfl

#print axioms dedup_empty
"""


def controls(scan, dedup, policy, checked, core, shard, names):
    def reject(index, name, old, new):
        args = [scan, dedup, policy, checked, core, shard, names]
        function = body(args[index], name)
        check(function.count(old) == 1, f"stale PcCombine scan mutation: {old}")
        args[index] = args[index].replace(function, function.replace(old, new), 1)
        try:
            translate(*args)
        except ValueError:
            return
        raise ValueError(f"accepted PcCombine scan mutation: {new}")

    reject(2, POLICY + "second_hash_for_small", "Shl(const 1_u64,", "Shl(const 0_u64,")
    reject(2, POLICY + "second_hash_for_small", "_0 = const false;", "_0 = const true;")
    reject(1, "dedup_named", "Eq(const SHARDS,", "Ne(const SHARDS,")
    dispatch_name = "scan_merge_sections_dispatch"
    reject(2, "PRODUCTION", "_1 = Shl(const 8_u64,", "_1 = Shl(const 0_u64,")
    reject(2, POLICY + "large_shards", "Ge(copy _2,", "Lt(copy _2,")
    reject(2, POLICY + "whole_dedup", "_0 = const false;", "_0 = const true;")
    reject(0, "validate_merge_id_capacity", "Gt(copy _1,", "Lt(copy _1,")
    reject(0, dispatch_name, "merge_input_bytes(copy _4, copy _5)", "merge_input_bytes(copy _4, copy _4)")
    reject(0, dispatch_name, "0: bb13, otherwise: bb10", "0: bb10, otherwise: bb13")
    reject(0, dispatch_name, "move _23, const ZeroSized:", "const true, const ZeroSized:")
    reject(0, dispatch_name, "copy _6, move _22)", "copy _6, move _17)")
    reject(0, dispatch_name + "::{closure#2}", ">::None;", ">::Some;")
    reject(0, "scan_merge_sections", "_8 = copy (_7.0: bool);", "_8 = const true;")
    reject(0, "scan_merge_sections::{closure#1}", "1: bb2, 0: bb3", "1: bb3, 0: bb2")
    reject(0, "scan_merge_sections::{closure#1}", "_16 = copy (*_23);", "_16 = const false;")
    reject(0, "scan_merge_sections::{closure#2}", "copy _2, copy _4", "copy _2, copy _3")
    reject(0, dispatch_name, "move _21, ScannedSectionsAny::<'_>::Small", "move _21, ScannedSectionsAny::<'_>::Large")
    reject(0, "scan_merge_sections", "0: bb12, otherwise: bb22", "0: bb22, otherwise: bb12")
    reject(4, IDS, "start: const 1_u64", "start: const 0_u64")
    reject(1, "record_and_strip", "hashed2: move _13", "hashed2: const false")
    reject(1, "record_and_dedup", "0: bb3, 1: bb2", "0: bb2, 1: bb3")
    reject(1, "record_and_dedup", "dedup_frags::<16, 17>", "dedup_frags::<32, 33>")
    reject(1, "record_and_dedup", "PreDedup::<'_>::Small(copy _16)", "PreDedup::<'_>::Large(copy _16)")
    reject(1, "dedup_frags", "copy _6, copy _15, copy _17", "copy _6, copy _17, copy _15")
    reject(1, "number_tables", "start: const 0_usize", "start: const 1_usize")
    reject(1, "dedup_named", "Ge(copy _25, const 65536_usize)", "Ge(copy _25, const 0_usize)")
    reject(1, "dedup_named", "end: const SHARDS", "end: const 0_usize")
    reject(1, "dedup_named::{closure#1}", "writes: move _64", "writes: move _52")
    reject(2, POLICY + "long_compare", "Ge(copy _2,", "Lt(copy _2,")
    reject(4, "countable", "checked_mul(move _5,", "checked_add(move _5,")
    reject(5, "merge_shard", "end: move _8", "end: const 1_usize")
    reject(6, "merge_names", "representative_bytes: copy _43", "representative_bytes: const 1_u64")
    reject(6, "join_chunks", "[0: bb9, 1: bb8", "[0: bb8, 1: bb9")
