"""Specialize ordering MIR to the read-only normal paths used by PcHandoff.

The handoff checker pins the enclosing functions, including the types elided
with ~ below. Each path matches entire blocks and follows normal successors.
Tests are predicates for *taking* the indicated path, including reaching its
return value (e.g. shuffle is the path to Ok(false)). The reverse control
projects the member and per-group loop bodies, not the subsequent relayout.
Trust Rust variant numbers, derived equality, valid output ids, standard
collection/iterator operations, and the projected SymbolList emptiness
and SectionFeatures profile bits.
"""
import re

from proof_mir import check

ORDER = "layout-bin-ordering"
OK = "_0 = Result::<(), anyhow::Error>::Ok(const ());"


def one(mir, pattern, pkg=ORDER):
    code, = mir(pkg, pattern + "$")
    return code


def match(actual, template):
    # Elide type paths and closure spans only. Never absorb stores or calls.
    pattern = re.escape(template).replace(r"\~", r"[^;=]*?")
    check(re.fullmatch(pattern, actual), f"expected {template}, got {actual}")


def edges(table):
    pairs = [part.split(": bb") for part in table.split(", ")]
    result = {k: int(v) for k, v in pairs}
    check(len(pairs) == len(result) and "otherwise" in result, table)
    return result


def arm(table, tag):
    return table.get(str(tag), table["otherwise"])


def test(table, succ, value):
    """Bool operand, or # followed by a natural discriminant."""
    if isinstance(value, str) and value.startswith("#"):
        operand = value[1:]
        if table["otherwise"] == succ:
            return " && ".join(f"({operand} != {int(k)})" for k, v in table.items() if v != succ)
        cases = [int(k) for k, v in table.items() if v == succ]
        check(cases, table)
        return "(" + " || ".join(f"{operand} == {n}" for n in cases) + ")"
    if isinstance(value, int):
        check(arm(table, value) == succ, table)
        return None
    check((arm(table, 0) == succ) != (arm(table, 1) == succ), table)
    return f"({value})" if arm(table, 1) == succ else f"!({value})"


def path(code, route, stop=None):
    terms = []
    for j, (pc, template, *operand) in enumerate(route):
        succ = route[j + 1][0] if j + 1 < len(route) else stop
        block = code[pc]
        if operand:
            head, table = block.removesuffix("];").rsplit(" -> [", 1)
            match(head, template)
            term = test(edges(table), succ, *operand)
            if term:
                terms.append(term)
        elif succ is None:
            match(block, template + "return;")
        elif not template or template.endswith(";"):
            match(block, (template + " " if template else "") + f"goto -> bb{succ};")
        else:
            match(block, template + f" -> [return: bb{succ}")
    return " && ".join(terms) or "true"


def words(code, start, arg, miss, hit):
    """Invert a length test and its byte trie, rejecting any unaccounted case."""
    length = re.fullmatch(
        rf"(_\d+) = PtrMetadata\(copy _{arg}\); (_\d+) = Eq\(copy \1, const (\d+)_usize\); "
        r"switchInt\(move \2\) -> \[(.*?)\];", code[start])
    size, table = int(length[3]), edges(length[4])

    def visit(pc, bs):
        if pc == hit:
            check(len(bs) == size, code[pc])
            return [bs]
        check(len(bs) < size, code[pc])
        prefix = f"switchInt(copy (*_{arg})[{len(bs)} of {size}]) -> ["
        check(code[pc].startswith(prefix) and code[pc].endswith("];"), code[pc])
        cases = edges(code[pc][len(prefix):-2])
        check(cases.pop("otherwise") == miss, code[pc])
        return [word for byte, dest in cases.items() for word in visit(dest, bs + [int(byte)])]

    return visit(arm(table, 1), []), arm(table, 0)


def any_word(name, choices):
    return "(" + " || ".join(f"{name} == {word}" for word in choices) + ")"


def priority(mir):
    names = one(mir, "^is_init_priority_output", "layout-bin-names")
    primary, fail = words(names, 0, 1, 1, 22)
    extra, miss = words(names, 26, 1, 28, 39)
    check((fail, miss) == (1, 28), "priority length misses")
    path(names, [(22, "_3 = const true;"), (23, "switchInt(move _3)", 1),
                 (24, "_0 = const true;"), (40, "")])
    common = [(1, "_3 = const false;"), (23, "switchInt(move _3)", 0), (25, "switchInt(copy _2)", "i.lld")]
    lld = path(names, common, 26)
    path(names, common + [(27, "_0 = const false;"), (40, "")])
    path(names, [(28, "_0 = const false;"), (40, "")])
    path(names, [(39, "_0 = const true;"), (40, "")])
    hit = f"{any_word('nm', primary)} || ({lld} && {any_word('nm', extra)})"
    path(one(mir, r"^sort_init_priority::\{closure#0\}"), [
        (0, "_3 = copy (*_2); _8 = no_retag copy ((*_1).0: &~); _6 = <~ as Index<OutputSectionId>>::index(copy _8, copy _3)"),
        (1, "_5 = &((*_6).0: ~); _9 = no_retag copy (*_5); _11 = copy (_9.0: ~) as *const [u8] "
            "(BoxDerefTransmute); _4 = &(*_11); _10 = no_retag copy ((*_1).1: &bool); _7 = copy (*_10); "
            "_0 = is_init_priority_output(move _4, move _7)"),
        (2, "")])
    # No access to priority_inputs on this path, even if nonempty.
    return path(one(mir, "^sort_init_priority"), [
        (0, "_96 = const false; _8 = copy (_2.0: bool); _9 = copy (_2.1: bool); _10 = copy (_2.2: bool); "
            "_11 = copy (_2.3: bool); switchInt(copy _8)", "i.reloc"),
        (1, "switchInt(copy _9)", "i.script"),
        (3, "_17 = &((*_6).1: ~); _16 = Vec::<~OutputSection>::len(move _17)"),
        (4, "_15 = std::ops::Range::<usize> { start: const 0_usize, end: move _16 }; "
            "_14 = <~ as Iterator>::map::<~>(move _15, OutputSectionId::from_usize_unchecked)"),
        (5, "_19 = &((*_6).1: ~); _20 = &_10; _18 = {closure@~} { outsecs__secs: move _19, lld: move _20 }; "
            "_13 = <~ as Iterator>::filter::<~>(move _14, move _18)"),
        (6, "_12 = <~ as Iterator>::collect::<Vec<OutputSectionId>>(move _13)"),
        (7, "_22 = &_12; _21 = Vec::<OutputSectionId>::is_empty(move _22)"),
        (8, "switchInt(move _21)", f"!(names.any (fun nm => {hit}))"),
        (9, OK), (53, "drop(_12)"), (54, "")])


def balanced(mir):
    pkg = "balanced-order-types"
    path(one(mir, r"::enabled::promoted\[0\]", pkg), [
        (0, "_1 = Compression::None; _0 = &_1; ")])
    start = (0, "_2 = copy ((*_1).2: bool); switchInt(move _2)", "i.startup")
    empty = "i.sections == 0"
    enabled = one(mir, "::enabled", pkg)
    off = path(enabled, [start,
        (1, "_4 = &((*_1).0: Compression); _5 = const BalancedOrder::enabled::promoted[0]; "
            "_3 = <Compression as PartialEq>::ne(move _4, move _5)"),
        (2, "switchInt(move _3)", "i.compression != 0"),
        (4, "_7 = &((*_1).1: std::vec::Vec<CompressionSection>); _6 = Vec::<CompressionSection>::is_empty(move _7)"),
        (5, "_0 = Not(move _6);"), (6, "")])
    # On this path enabled returns !is_empty, so its false result requires emptiness.
    off += f" && ({empty})"
    code = path(one(mir, "::orders_code", pkg), [start,
        (1, "_4 = &((*_1).1: std::vec::Vec<CompressionSection>); _3 = Vec::<CompressionSection>::is_empty(move _4)"),
        (2, "switchInt(move _3)", empty),
        (3, "_5 = discriminant(((*_1).0: Compression)); switchInt(move _5)", "#i.compression"),
        (5, "_0 = const false;"), (7, "")])
    return off, code


def graph(mir):
    pkg = "call-graph-types"
    path(one(mir, r"::enabled::promoted\[0\]", pkg), [
        (0, "_1 = CallGraphProfileSort::None; _0 = &_1; ")])
    path(one(mir, "::enabled", pkg), [
        (0, "_2 = &_1; _3 = const CallGraphProfileSort::enabled::promoted[0]; "
            "_0 = <CallGraphProfileSort as PartialEq>::ne(move _2, move _3)"),
        (1, "")])
    enabled = "i.profile != 0"
    path(one(mir, r"::plans::promoted\[0\]"), [(0, "_1 = []; _0 = &mut _1; ")])
    plans = path(one(mir, "::plans"), [
        (0, "_4 = copy ((*_1).7: bool); switchInt(move _4)", "i.lld"),
        (2, "_5 = const CodeOrder::<'_, '_>::plans::promoted[0]; "
            "_3 = copy _5 as &mut [~ScriptSecPlan] (PointerCoercion(Unsize, Implicit));"),
        (3, "_7 = copy ((*_1).5: bool); switchInt(move _7)", "i.reloc"),
        (4, "_8 = copy ((*_1).6: bool); switchInt(move _8)", "i.script"),
        (6, "_6 = const true;"),
        (9, "_11 = no_retag copy _3; _0 = core::bool::<impl bool>::then_some::<&mut [ScriptSecPlan]>(move _6, move _11)"),
        (10, "")])
    path(one(mir, r"::apply_call_graph::\{closure#0\}"), [
        (0, "_4 = no_retag copy (*_2); _3 = copy ((*_4).9: ~SectionFeatures); "
            "_0 = ~SectionFeatures::has_cg_profile(move _3)"),
        (1, "")])
    return plans + " && " + path(one(mir, "::apply_call_graph"), [
        (0, "_163 = const false; _165 = const false; _164 = const false; _163 = const true; "
            "_8 = CodeOrder::<'_, '_>::plans(copy _1, copy _3)"),
        (1, "_9 = discriminant(_8); switchInt(move _9)", 1),
        (2, "_7 = move ((_8 as Some).0: &mut [~]); _10 = copy ((*_1).2: ~); _11 = copy ((*_1).4: ~); "
            "_12 = copy ((*_1).9: ~); _13 = copy ((*_1).10: bool); _14 = copy ((*_1).14: ~); "
            "_15 = copy ((*_1).13: ~CallGraphProfileSort); _16 = core::slice::<impl [NamedCallGraphEdge]>::is_empty(copy _14)"),
        (4, "_18 = CallGraphProfileSort::enabled(copy _15)"),
        (5, "switchInt(move _18)", enabled),
        (6, "switchInt(copy _16)", "i.edges == 0"),
        (7, "_20 = core::slice::<impl [&ObjectFile<'_>]>::iter(copy _10)"),
        (9, "_19 = &mut _20; _17 = <~ as Iterator>::any::<{closure@~}>(move _19, const ZeroSized: {closure@~})"),
        (140, ""),
        (10, "_22 = CallGraphProfileSort::enabled(copy _15)"),
        (11, "switchInt(move _22)", enabled),
        (12, "_23 = copy _17; switchInt(move _23)", "i.profiles.any id"),
        (15, "_24 = core::slice::<impl [NamedCallGraphEdge]>::is_empty(copy _14)"),
        (16, "_21 = Not(move _24);"),
        (17, "_25 = copy _21; switchInt(move _25)", "!(i.edges == 0)"),
        (18, "_27 = &_4; _26 = Vec::<InputSectionId>::is_empty(move _27)"),
        (19, "switchInt(move _26)", "pre == 0"),
        (20, OK),
        (133, "switchInt(copy _163)", 1),
        (132, "drop(_4)"), (123, "")])


def link(mir):
    code = one(mir, "^apply_link_order")
    # Unrelated checked arithmetic shifts the result local and final blocks.
    shift = 0 if "_356 =" in code[0] else 3
    result = f"_{346 - shift}"
    flags = "".join(f"_{n - shift} = const false; " for n in [356, 354, 355, 353, 352, 351])
    return path(code, [
        (0, flags + "_9 = copy (_4.0: &[~InputSectionId]); _10 = move (_4.1: &mut [~ScriptSecPlan]); "
            "_11 = copy (_7.0: bool); _12 = copy (_7.1: bool); _13 = copy (_7.2: bool); "
            "_14 = Vec::<LinkOrderTarget>::new()"),
        (1, "_15 = core::slice::<impl [InputSectionId]>::is_empty(copy _9)"),
        (2, "switchInt(move _15)", "i.links == 0"),
        (217 - shift, f"{result} = move _14; _0 = Result::<Vec<LinkOrderTarget>, anyhow::Error>::Ok(move {result});"),
        (227 - shift, "")])


def section_order(mir):
    path(one(mir, r"^apply_section_order::promoted\[1\]"), [
        (0, "_1 = bald_args_elf::SectionOrder::Input; _0 = &_1; ")])
    code = one(mir, "^apply_section_order")
    entry = [
        (0, "_165 = const false; _164 = const false; _12 = discriminant((*_6)); switchInt(move _12)", "#i.order"),
        (1, "_11 = const false;"),
        (3, "_14 = const apply_section_order::promoted[1]; "
            "_13 = <bald_args_elf::SectionOrder as PartialEq>::ne(copy _6, move _14)"),
        (4, "switchInt(move _13)", "i.order != 0")]
    skip = path(code, entry + [(97, OK), (101, "")])

    # Negative control: scriptless entry, a placed member's push, then
    # the sorted group's reverse. No assumption that Reverse is a no-op.
    start = path(code, entry + [
        (5, "switchInt(copy _4)", "i.reloc"), (6, "switchInt(copy _5)", "i.script"),
        (8, "switchInt(copy _5)", "i.script"),
        (11, "_19 = <HashMap<~> as std::default::Default>::default()"),
        (12, "_22 = &(*_9); _21 = placed_inputs(move _22)"),
        (13, "_20 = <~ as IntoIterator>::into_iter(move _21)"),
        (14, "_23 = move _20;")], 15)
    fixed = one(mir, r"^apply_section_order::\{closure#0\}")
    pc, literals = 0, []
    seen = set()
    while pc != 1:
        check(pc not in seen, "cyclic length tests")
        seen.add(pc)
        names, pc = words(fixed, pc, 2, 1, 67)
        literals.extend(names)
    path(fixed, [(1, "_0 = const false;"), (68, "")])
    path(fixed, [(67, "_0 = const true;"), (68, "")])
    member = path(code, [
        (15, "_25 = &mut _23; _24 = <~ as Iterator>::next(copy _25)"),
        (16, "_26 = discriminant(_24); switchInt(move _26)", 1),
        (18, "_27 = copy (((_24 as Some).0: ~).0: ~OutputSectionId); _28 = copy (((_24 as Some).0: ~).1: u64); "
             "_29 = copy (((_24 as Some).0: ~).2: ~InputSectionId); _31 = &((*_8).1: ~); "
             "_30 = <~ as Index<OutputSectionId>>::index(move _31, copy _27)"),
        (20, "_33 = &_18; _36 = &((*_30).0: ~); _157 = no_retag copy (*_36); "
             "_166 = copy (_157.0: ~) as *const [u8] (BoxDerefTransmute); _35 = &(*_166); _34 = (move _35,); "
             "_32 = <{closure@~} as Fn<(&[u8],)>>::call(move _33, move _34)"),
        (21, "switchInt(move _32)", any_word("memberName", literals)),
        (22, "_37 = copy _11; switchInt(move _37)", 0),
        (28, "_47 = &mut _19; _46 = HashMap::<~>::entry(move _47, copy _27)"),
        (29, "_45 = std::collections::hash_map::Entry::<'_, ~>::or_default(move _46)"),
        (30, "_48 = (copy _28, copy _29); _44 = Vec::<(u64, InputSectionId)>::push(copy _45, move _48)"),
        (113, "")], 15)
    path(code, [
        (15, "_25 = &mut _23; _24 = <~ as Iterator>::next(copy _25)"),
        (16, "_26 = discriminant(_24); switchInt(move _26)", 0),
        (19, "_52 = &_19; _51 = HashMap::<~>::keys(move _52)"),
        (31, "_50 = <~ as Iterator>::copied::<'_, OutputSectionId>(move _51)"),
        (32, "_49 = <~ as Iterator>::collect::<Vec<OutputSectionId>>(move _50)"),
        (33, "_165 = const true; _55 = &mut _49; _54 = <Vec<OutputSectionId> as DerefMut>::deref_mut(move _55)"),
        (34, "_53 = core::slice::<impl [OutputSectionId]>::sort_unstable(copy _54)"),
        (35, "_56 = shuffle_rules(copy _6)"),
        (36, "_165 = const false; _58 = move _49; _57 = <Vec<OutputSectionId> as IntoIterator>::into_iter(move _58)"),
        (37, "_59 = move _57;")], 38)
    reverse = path(code, [
        (38, "_61 = &mut _59; _60 = <~ as Iterator>::next(copy _61)"),
        (39, "_62 = discriminant(_60); switchInt(move _62)", 1),
        (40, "_63 = copy ((_60 as Some).0: ~OutputSectionId); _66 = &mut _19; _67 = &_63; "
             "_65 = HashMap::<~>::remove::<OutputSectionId>(move _66, copy _67)"),
        (42, "_64 = Option::<Vec<(u64, InputSectionId)>>::unwrap(move _65)"),
        (43, "_70 = &mut _64; _69 = <Vec<(u64, InputSectionId)> as DerefMut>::deref_mut(move _70)"),
        (44, "_68 = core::slice::<impl [(u64, InputSectionId)]>::sort_unstable(copy _69)"),
        (45, "_75 = &_64; _74 = Vec::<(u64, InputSectionId)>::len(move _75)"),
        (51, "_73 = Lt(move _74, const 2_usize); switchInt(move _73)", "decide (count < 2)"),
        (52, "_72 = discriminant((*_6)); switchInt(move _72)", "#i.order"),
        (50, "_77 = &mut _64; _76 = <Vec<(u64, InputSectionId)> as DerefMut>::deref_mut(move _77)"),
        (53, "_71 = core::slice::<impl [(u64, InputSectionId)]>::reverse(copy _76)"),
        (114, "")], 87)
    return skip, f"{start} && {member} && {reverse}"


def decode(mir):
    off, code = balanced(mir)
    order, reverse = section_order(mir)
    lines = path(one(mir, "^apply_section_ordering"), [
        (0, "_77 = const false; _9 = copy (_3.0: bool); _10 = copy (_3.1: ~); _11 = copy (_4.0: ~); "
            "_12 = copy (_4.1: ~); switchInt(copy _9)", "i.reloc"),
        (1, "_13 = discriminant(_12); switchInt(move _13)", "i.fragment"),
        (3, "_15 = core::slice::<impl [Vec<u8>]>::is_empty(copy _11)"),
        (4, "switchInt(move _15)", "i.lines == 0"), (8, OK), (45, "")])
    shuffle = path(one(mir, "^shuffle_before_ordering"), [
        (0, "_8 = copy (_4.0: bool); _9 = copy (_4.1: bool); _10 = copy (_4.2: bool); _11 = copy (_4.3: bool); "
            "_12 = move (_7.0: &mut ~OutSecs); _13 = move (_7.1: &mut [~]); _14 = move (_7.2: &mut [~]); "
            "switchInt(copy _8)", "i.lld"),
        (2, "_15 = const false;"), (5, "_17 = copy _15; switchInt(move _17)", 0),
        (14, "_24 = copy _15; _0 = Result::<bool, anyhow::Error>::Ok(move _24);"), (15, "")])
    symbols = path(one(mir, "::apply_symbols"), [
        (0, "_33 = no_retag copy ((*_1).11: &~SymbolList); _6 = SymbolList::is_empty(copy _33)"),
        (1, "switchInt(move _6)", "i.symbols == 0"), (21, OK), (23, "")])
    return dict(priority=priority(mir), lines=lines, shuffle=shuffle, symbols=symbols, graph=graph(mir),
                order=order, link=link(mir), balanced=off, code=code, reverse=reverse)
