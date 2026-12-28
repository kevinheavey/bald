"""Check the GNU x86-64 no-note merge slice of bin_finish in development MIR.

Call verify on each directory of --emit=mir outputs. Follow normal edges
including the report loop, check operands at the producer and consumer, and
pin the audited blocks (including erased writes and drops). The projection
retains cardinalities only on the empty paths. Trust normal return of
unrelated predicates, the language's enum discriminants, standard primitive
defaults, fresh empty maps, Mutex, iterator, sorting and Rayon laws. No unwind claim.
"""

from hashlib import sha256
from pathlib import Path
import re

from proof_mir import check

LEAN = Path(__file__).with_name("DriverPcMetadataProperties.lean")
PINS = {
    "checked": "046f1b0e740e96d6eb8e9190e53acf9a7bf1ad027325549d7b27f5361be5edc1",
    "unchecked": "45314214f3ab067aa26d759400ed37251d06077d61b3cf91db79311be94f9269",
}


def read(root):
    def bodies(name):
        text = (root / f"bald-{name}.mir").read_text()
        return re.findall(r"^(?:fn |const )[^\n]*? \{\n.*?^}", text, re.M | re.S)

    def pick(items, pattern):
        # The second is a copy for CTFE when the function is const.
        return next(x for x in items if re.search(pattern, x.splitlines()[0]))

    gnu, attrs = bodies("gnu-properties"), bodies("layout-bin-attrs")
    args, meta = bodies("args-elf"), bodies("gnu-property-metadata")
    arch = bodies("elf-types")
    functions = {
        "merge": pick(gnu, r"^fn merge\("),
        "new": pick(gnu, r"::new\(.* -> Target "),
        "maps": pick(gnu, r"::default\(\) -> Merged "),
        "riscv": pick(gnu, r"^fn merge::\{closure#0\}\("),
        "parse": pick(gnu, r"^fn merge::\{closure#6\}\("),
        "push": pick(gnu, r"^fn merge::\{closure#6\}::\{closure#1\}\("),
        "ordered": pick(gnu, r"^fn merge::\{closure#9\}\("),
        "sort": pick(gnu, r"^fn merge::\{closure#10\}\("),
        "donors": pick(gnu, r"^fn just_symbols::read\("),
        "reports": pick(gnu, r"^fn feature_reports\("),
        "forced": pick(gnu, r"^fn feature_reports::\{closure#0\}\("),
        "append": pick(meta, r"::append\(_1: Metadata"),
        "meta": pick(meta, r"::default\(\) -> Metadata "),
        "stack": pick(attrs, r"^fn finish_stack\("),
        "cet": pick(args, r"::default\(\) -> CetOptions "),
        "report": pick(args, r"::default\(\) -> CetReport "),
        "eq": pick(args, r"::eq\(_1: &CetReport"),
    }
    for name in ["is_x86_family", "is_x86_64", "is_aarch64", "e_machine"]:
        functions[name] = pick(arch, rf"::{name}\(_1: Arch\)")
    for key in ["merge::promoted[4]", "feature_reports::promoted[0]", "feature_reports::promoted[1]"]:
        functions[key] = pick(gnu, "^const " + re.escape(key) + ":")
    text = (root / "bald-elf-types.mir").read_text()
    constants = dict(re.findall(r"^const (\w+): u\d+ = const (\d+)_u\d+;", text, re.M))
    return functions, constants


def blocks(body):
    pairs = re.findall(r"^    bb(\d+): \{\n(.*?)^    }", body, re.M | re.S)
    code = {int(i): " ".join(c.split()) for i, c in pairs}
    check(len(code) == len(pairs), "duplicate block")
    return code


def walk(code, tests=(), *, stop=None):
    """Read exactly the indicated switch operands and follow their MIR edges."""
    i, steps, remaining = 0, [], list(tests)
    while len(steps) < 200:
        if i == stop:
            check(not remaining, "early stop")
            return " ".join(steps)
        c = code[i]
        steps.append(c)
        if c.endswith("return;"):
            check(stop is None and not remaining, "early return")
            return " ".join(steps)
        if "switchInt(" in c:
            check(remaining, "extra branch")
            local, value = remaining.pop(0)
            check(f"switchInt({local})" in c, f"wrong switch in bb{i}")
            arms = dict(re.findall(r"(\d+|otherwise): bb(\d+)", c))
            i = int(arms.get(str(value), arms["otherwise"]))
        else:
            dest, = re.findall(r"(?:return: |goto -> |success: )bb(\d+)", c)
            i = int(dest)
    raise ValueError("property path has a cycle")


def expect(path, *terms):
    for term in terms:
        _, sep, path = path.partition(term)
        check(sep, f"missing property step {term}")


def defaults(f):
    check(walk(f["report"]) == "_0 = CetReport::None; return;", "CetReport default")
    expect(walk(f["eq"]), "discriminant((*_1))", "discriminant((*_2))", "_0 = Eq(move _3, move _4)")
    for k, code in f.items():
        if "promoted" in k:
            expect(walk(code), "_1 = bald_args_elf::CetReport::None;", "_0 = &_1;")
    path = walk(f["cet"])
    defaults = dict(re.findall(r"(_\d+) = <(\S+) as std::default::Default>::default\(\)", path))
    fields = re.findall(r"(\w+): move (_\d+)", path.partition("_0 = CetOptions { ")[2])
    check(len(fields) == len(defaults) == 27, "CetOptions aggregate")
    values = {"bool": "false", "CetReport": "false", "u32": "0", "Option<bool>": "none"}
    used = [3, 12, 13, 14, 17, 18, 20, 21, 22, 23, 24]
    return {i: (fields[i][0], values[defaults[fields[i][1]]]) for i in used}


def helpers(f):
    expect(walk(f["new"]), "_0 = Target { arch: copy _1, lld: copy _2 }")
    expect(walk(f["e_machine"], [("move _2", 0)]), "_0 = const EM_X86_64;")
    expect(walk(f["is_x86_family"], [("move _3", 0), ("move _2", 0)]),
           "_2 = const false", "_0 = Arch::is_x86_64(copy _1)")
    expect(walk(f["is_x86_64"], [("move _2", 0)]), "_0 = const true")
    expect(walk(f["is_aarch64"], [("move _2", 0)]), "_0 = const false")
    expect(walk(f["riscv"]), "_3 = copy ((*_4).3: u16)", "_0 = Eq(move _3, const bald_elf_types::EM_RISCV)")
    expect(walk(f["donors"]), "_7 = core::slice::<impl [String]>::iter(copy _1)", "_6 = ", "::map::<",
           "(move _7, move _8)", "_0 = ", "::collect::<", "(move _6)")
    expect(walk(f["maps"]), "_1 = <HashMap", ">::default()", "_2 = <HashMap", ">::default()", "_3 = <HashMap",
           ">::default()", "_0 = Merged { and_props: move _1, or_and_props: move _2, or_props: move _3 }")
    expect(walk(f["meta"]), "_1 = <Option<u64>", "_2 = <bool", "_3 = <Option<CoreInfo>",
           "_0 = Metadata { stack: move _1, no_copy: move _2, pauth: move _3 }")
    append = walk(f["append"], [("move _4", 0), ("move _8", 0)])
    expect(append, "_4 = discriminant((_1.0:", "_8 = copy (_1.1: bool)")
    stack = walk(f["stack"], [("copy _5", 0), ("move _7", 0)])
    expect(stack, "_7 = Ne(copy _2, const 0_u64)")
    check("::push" not in append and "stack_size(" not in stack, "stack/no-copy insertion")
    # Four report tests plus the final force-ibt fallback.
    report = walk(f["reports"], [("copy _2", 1), ("move _32", 0)] +
                  [("move _45", 1), ("move _51", 0)] * 4 +
                  [("move _45", 0), ("move _57", 1), ("move _60", 0)])
    expect(report, "_5 = Vec::<", ">::new()", "_11 = copy (_1.22:", "_19 = copy (_1.23:",
           "_27 = copy (_1.17:", "_32 = copy (_1.12:", "_37 = copy (_1.17:",
           "_9 = [move _10, move _16, move _24, move _34]", "as Some).0:", ".3: bald_args_elf::CetReport)",
           "_51 = <CetReport as PartialEq>::ne(move _52, move _53)", "_58 = &(_1.17:",
           "_57 = <CetReport as PartialEq>::eq(move _58, move _59)", "_60 = copy (_1.13:",
           "_67 = move _5", "_0 = (const bald_elf_types::GNU_PROPERTY_X86_FEATURE_1_AND, move _67)")
    check("::push" not in report, "report insertion")
    expect(walk(f["forced"], [("copy _2", 0)]), "_0 = const false")


def parse_results(f):
    """Check both kinds of held error and the sole warning producer."""
    row = f["parse"]
    read = [("move _15", 0)]
    corrupt = read + [("move _27", 1)]
    failure = walk(row, [("move _15", 1)])
    success = walk(row, read + [("move _27", 0)])
    fatal = walk(row, corrupt + [("move _31", 1)])
    warn = walk(row, corrupt + [("move _31", 0)])
    for path in (failure, success, fatal, warn):
        expect(path, "_3 = copy (_2.0: usize)", "(_2.1: &bald_input_types::InputSectionId)",
               "_4 = copy (*_58)", "InputSectionId::file(copy _4)", "InputSectionId::section(copy _4)",
               "_11 = SectionId::index(move _12)", "_14 = ObjectFile::<'_>::section_bytes(copy _61, copy _11)",
               "_13 = ", "as Try>::branch(move _14)", "_15 = discriminant(_13)")
        check("Diagnostics::warn" not in path, "parallel diagnostic")
    expect(failure, "_16 = move ((_13 as Break).0:", "_0 = ", "::from_residual(copy _16)")
    for path in (success, fatal, warn):
        expect(path, "_17 = copy ((_13 as Continue).0:", "_21 = bald_gnu_property_metadata::read::",
               "(copy _17, move _22, move _23, copy _18, move _24, move _25, move _26)",
               "_27 = discriminant(_21)")
    for path in (failure, success, fatal):
        check("Mutex::" not in path, "unexpected deferred warning")
    expect(success, "_28 = move ((_21 as Ok).0:", "_20 = move _28", "_0 = Result::", "::Ok(move _20)")
    for path in (fatal, warn):
        expect(path, "_30 = &((_21 as Err).0:", "_31 = copy ((*_30).1: bool)")
    expect(fatal, "_29 = move ((_21 as Err).0:", "_38 = &_29", "_34 = format(move _35)",
           "_33 = must_use::<String>(move _34)", "_32 = anyhow::error::", "::msg::<String>(move _33)",
           "_0 = Result::", "::Err(move _32)")
    expect(warn, "_44 = move ((_21 as Err).0:", "_50 = &_44", "_46 = format(move _47)",
           "_45 = must_use::<String>(move _46)", "_75 = no_retag copy ((*_1).4: &bald_par::Mutex",
           "_57 = ", "position: copy _3, message: move _45", ">::with::", "(copy _75, move _57)",
           "_20 = <(Vec<(u32, u32)>, bald_gnu_property_metadata::Metadata) as std::default::Default>::default()",
           "_0 = Result::", "::Ok(move _20)")
    push = walk(f["push"])
    expect(push, "_4 = copy (_1.0: usize)", "_5 = move (_1.1: std::string::String)",
           "_3 = (move _4, move _5)", "Vec::<(usize, String)>::push(copy _2, move _3)")
    check(warn.count(">::with::") == push.count("::push(") == 1, "warning multiplicity")
    for key in ["ordered", "sort"]:
        expect(walk(f[key]), "_3 = &((*_2).0: bald_input_types::InputSectionId)", "_4 = copy (*_3)",
               "_0 = InputSectionId::file(move _4)")


def note_loops(code, tests, checked):
    """Audit a queued warning and both Result edges in addition to the empty path.

    Up to the metadata fold, two overflow temporaries precede the batch
    locals in checked MIR. Spell operands in checked numbering below.
    """
    def local(i):
        return i if checked else i - 2

    def batch(path, *terms):
        def operand(m):
            return "_" + str(local(int(m[1])))
        expect(path, *(re.sub(r"\b_(\d{2,3})\b", operand, s) for s in terms))

    # One Some must print its message, drop it, then return to the very
    # same iterator. None exits before attributes and file-order sorting.
    warning = walk(code, tests[:5] + [(tests[5][0], 1)] + tests[5:])
    batch(warning, "_63 = Vec::<(usize, String)>::new()", "_62 = bald_par::Mutex::",
          ">::new(move _63)", "_67 = Par::iter::", "(copy _1, copy _4)", "_66 = ",
          "IndexedParallelIterator>::enumerate(move _67)", "_72 = &_62", "_68 = ",
          "corrupt_notes: move _72", "_65 = ", "ParallelIterator>::map::", "(move _66, move _68)",
          "_64 = ", "ParallelIterator>::collect::<Vec<Result<", "(move _65)",
          "_74 = move _62", "_73 = bald_par::Mutex::", ">::into_inner(move _74)",
          "_77 = &mut _73", "_76 = ", "::deref_mut(move _77)", ">::sort_unstable(copy _76)",
          "_79 = move _73", "_78 = ", "::into_iter(move _79)", "_80 = move _78",
          "_82 = &mut _80", "_81 = ", "::next(copy _82)", "_83 = discriminant(_81)",
          "_84 = move (((_81 as Some).0: (usize, std::string::String)).1:", "_88 = &_84",
          "_87 = (move _88,)", "(_87.0: &std::string::String)", "_90 = ", "::new_display::",
          "_89 = [move _90]", "_92 = &_89", "_86 = Arguments::", "(move _91, copy _92)",
          "Diagnostics::warn(copy _2, move _86)", "drop(_84)", "_82 = &mut _80",
          "_81 = ", "::next(copy _82)", "_83 = discriminant(_81)", "drop(_80)", "Atomic::<bool>::new")
    check(warning.count("Diagnostics::warn(") == 1, "warning loop")

    # Force the out-of-order arm, then consume one sorted result. The
    # collection is Vec<Result<...>>, so even failures wait until here.
    row = tests[:8] + [(tests[8][0], 0), (tests[9][0], 1)]
    tag = f"move _{local(138)}"
    # The parsed vector was moved, the feature vector and all maps live.
    drops = [("copy _" + str(i if checked else i - 10), int(i != 592))
             for i in [592, 590, 595, 594, 593]]
    error = walk(code, row + [(tag, 1)] + drops)
    batch(error, "drop(_80)", "_116 = ", ">::iter(copy _4)", "_115 = ", "(move _116)",
          "_117 = move _64", "_114 = ", "::zip::", "(move _115, move _117)",
          "_113 = ", "::collect::", "(move _114)", "_120 = &_113", "_119 = ", "::deref(move _120)",
          "_118 = ", "::is_sorted_by_key::", "(copy _119,", "_123 = &mut _113",
          "_122 = ", "::deref_mut(move _123)", "::sort_by_key::<FileId,", "(copy _122,",
          "_125 = move _113", "_124 = ", "::into_iter(move _125)", "_126 = move _124",
          "_128 = &mut _126", "_127 = ", "::next(copy _128)", "_129 = discriminant(_127)",
          "_131 = move (((_127 as Some).0:", ")).1: std::result::Result", "_137 = move _131",
          "_136 = ", "as Try>::branch(move _137)", "_138 = discriminant(_136)",
          "_139 = move ((_136 as Break).0:", "_0 = ", "::from_residual(copy _139)", "return;")
    check(error.count("_0 = ") == 1, "overwritten residual")
    normal = walk(code, row + [(tag, 0), (f"move _{local(141)}", 0)], stop=116 if checked else 114)
    batch(normal, "_104 = <bald_gnu_property_metadata::Metadata as std::default::Default>::default()",
          "_140 = move ((_136 as Continue).0:", "_134 = copy (_140.0:", "_135 = copy (_140.1:",
          "_171 = &mut _104", "Metadata::merge(move _171, copy _135)", "_173 = move _134",
          "::into_iter(move _173)")


def merge_path(code, checked):
    # AArch64, pauth error, RISC-V and report flags are false. Try::Continue
    # has tag zero. Empty zip is sorted. All three next calls return None. Take
    # the x86 arm, bypass the property writes, drop the live feature vector.
    locals_ = ([11, 12, 18, 43, 55, 83, 11, 11, 118, 129, 11, 354, 11, 10, 464, 468,
                474, 11, 18, 18, 523, 43, 9, 565, 590] if checked else
               [11, 12, 18, 42, 54, 81, 11, 11, 116, 127, 11, 352, 11, 10, 457, 461,
                467, 11, 18, 18, 513, 42, 9, 555, 580])
    moves = {2, 5, 6, 9, 10, 12, 15, 16, 17, 21, 24}
    tests = [(("move" if i in moves else "copy") + f" _{v}", int(i in {9, 14, 25}))
             for i, v in enumerate(locals_, 1)]
    path = walk(code, tests)
    note_loops(code, tests, checked)
    check("Diagnostics::warn(" not in path, "warning on empty input")
    expect(path, "_8 = copy (_7.0:", "_9 = copy (_7.1:", "_10 = Arch::is_x86_family(copy _8)",
           "_11 = Arch::is_aarch64(copy _8)", "_14 = &(_6.3:", "_15 = const merge::promoted[4]",
           "_13 = <CetReport as PartialEq>::eq(move _14, move _15)", "not::<bool>(move _13)",
           "Par::iter::", "(copy _1, copy _3)", "::any::<", "_20 = <Merged as std::default::Default>::default()",
           ">::iter(copy _3)", "::rev(", "::take_while::<", "::count(", "PtrMetadata(copy _3)",
           "Sub", ">::index(copy _3,", "Par::iter::", "(copy _1, copy _25)", "::filter::<", "::count(",
           "feature_reports(copy _6, copy _10, copy _11, copy _9)", "::is_empty(", "Not(",
           "just_symbols::read::", "(copy _5, copy _9, copy _11,", "as Try>::branch(", "as Continue).0:",
           "Vec::<Donor<'_>>::len(", "Add", "Par::iter::", "(copy _1, copy _4)", "::map::<", "::collect::<",
           "<bald_gnu_property_metadata::Metadata as std::default::Default>::default()",
           "[InputSectionId]>::iter(copy _4)", "::copied::<", "::zip::<", "::collect::<",
           ">::is_sorted_by_key::<", "::into_iter(", "::next(", "discriminant(",
           "Option::<CoreInfo>::None", "[Donor<'_>]>::iter(", "::enumerate(", "::into_iter(", "::next(",
           "discriminant(", "(_20.0:", "(_20.1:", "(_20.2:", "::into_iter(", "::filter::<", "::map::<",
           "::into_iter(", "::map::<", "::filter::<", "::chain::<", "::chain::<", "::collect::<",
           "switchInt(copy _10)", "(_6.18: u32)", "const 0_u32)", "discriminant((_6.24:",
           "Option::<CoreInfo>::is_some_and", "::into_iter(", "::filter::<", "::filter_map::<",
           "::collect::<Vec<GnuProperty>>", "::find::<", "::is_some_and::<", "Metadata::append(",
           "switchInt(copy _9)", "discriminant(", "::sort_unstable(",
           "_0 = Result::<Vec<GnuProperty>, anyhow::Error>::Ok(")
    # Follow the exact vector from collection through append and sort to Ok.
    out, meta, arg, props, ptr, dest = ((547, 104, 555, 556, 572, 573) if checked else (537, 102, 545, 546, 562, 563))
    expect(path, f"_{out} = ", "::collect::<Vec<GnuProperty>>", f"_{arg} = move _{meta}; _{props} = &mut _{out}",
           f"Metadata::append(move _{arg}, copy _{props},", f"_{ptr} = &mut _{out}", f"::deref_mut(move _{ptr})",
           f"::sort_unstable(copy _{ptr-1})", f"_{dest} = move _{out};",
           f"_0 = Result::<Vec<GnuProperty>, anyhow::Error>::Ok(move _{dest})")
    check(all(term not in path for term in ("::push(", "::entry(", "::insert(", "report_missing", "Merged::add")),
          "unexpected update")
    return path


def mask(path, fields, constants, checked):
    """Recover forced from the boolean fields, products and BitOr chain."""
    values = {}
    kinds = []
    for stmt in path.split("; "):
        if match := re.search(r"(_\d+) = copy \(_6\.(\d+): bool\)", stmt):
            dest, field = match.groups()
            values[dest] = f"c.{fields[int(field)][0]}"
        if match := re.search(r"(_\d+) = <u32 as From<bool>>::from\(move (_\d+)\)", stmt):
            dest, src = match.groups()
            values[dest] = values[src] + ".toNat"
        if match := re.search(r"(_\d+) = (Mul\w*)\((?:copy|move) (_\d+), const bald_elf_types::(\w+)\)", stmt):
            dest, op, src, key = match.groups()
            check(op == ("MulWithOverflow" if checked else "Mul"), op)
            values[dest] = values[src] + " * " + constants[key]
            kinds.append(key)
        if match := re.search(r"(_\d+) = move \((_\d+)\.0: u32\)", stmt):
            dest, src = match.groups()
            if src in values:
                values[dest] = values[src]
        if match := re.search(r"(_\d+) = BitOr\(move (_\d+), move (_\d+)\)", stmt):
            dest, lhs, rhs = match.groups()
            values[dest] = values[lhs] + " |||\n    " + values[rhs]
    check(len(kinds) == 4, "forced factors")
    src, = re.findall(r"Ne\(copy (_\d+), const 0_u32\)", path)
    return values[src]


def lengths(path, maps, checked):
    """Decode cardinality flow from the three map defaults to the final Vec.
    map and into_iter preserve length. filter, filter_map and collection
    into a map propagate only a known zero. chain adds the two lengths.
    """
    fields = re.findall(r"(\w+): move (_\d+)", walk(maps).partition("Merged { ")[2])
    values, code = {}, []
    for name, local in fields:
        expect(walk(maps), local + " = <HashMap", "as std::default::Default>::default()")
        code.append(f"  let {name} := 0")
    for stmt in path.split("; "):
        if get := re.fullmatch(r"(_\d+) = move \(_20\.(\d+): std::collections::HashMap.*\)", stmt):
            values[get[1]] = fields[int(get[2])][0]
        if moved := re.fullmatch(r"(_\d+) = move (_\d+)", stmt):
            if moved[2] in values:
                values[moved[1]] = values[moved[2]]
        call = re.fullmatch(r"(_\d+) = <.* as (?:IntoIterator|Iterator)>::(\w+)(?:::(<.*>))?"
                            r"\((?:move|copy) (_\d+)(.*?)\) -> .*", stmt)
        if not call or call[4] not in values:
            continue
        dest, op, ty, source, more = call.groups()
        value = values[source]
        if op == "chain":
            second, = re.findall(r", move (_\d+)", more)
            value = f"({value} + {values[second]})"
        elif op in ("filter", "filter_map") or (op == "collect" and ty.startswith("<HashMap")):
            name = f"len{len(code)}"
            code.append(f"  let {name} ← shrinking {value}")
            value = name
        else:
            check(op in ("into_iter", "map") or (op, ty) == ("collect", "<Vec<GnuProperty>>"), op)
        values[dest] = value
    return "\n".join(code), values["_573" if checked else "_563"]


def project(functions, constants, checked):
    f = {k: blocks(fn) for k, fn in functions.items()}
    fields = defaults(f)
    helpers(f)
    # Connect the selected closure bodies to these call sites. The numeric
    # closure indices alone do not identify the argument of map or with.
    for caller, callee in [("merge", "parse"), ("parse", "push"), ("merge", "ordered"), ("merge", "sort")]:
        closure, = re.findall(r"\{closure@[^}]+\}", functions[callee].splitlines()[0])
        check(closure in functions[caller], f"missing {callee} closure")
    parse_results(f)
    path = merge_path(f["merge"], checked)
    result = mask(path, fields, constants, checked)
    flow, output = lengths(path, f["maps"], checked)
    check(constants["EM_X86_64"] == "62", "machine number")
    report_fields = re.findall(r"copy \(_1\.(\d+): bald_args_elf::CetReport\)",
                               " ".join(f["reports"][i] for i in [2, 3, 4, 8]))
    reports = ", ".join("c." + fields[int(i)][0] for i in report_fields)
    values = "\n".join("  " + k + " := " + v for k, v in fields.values())
    # Merged::default gives three empty maps. No additions are reachable
    # before the x86 branch. The empty property map passes filter_map,
    # append has no stack or no-copy field, PAuth is None, sort preserves
    # length, and finish_stack returns without changing the vector.
    return f"""def defaults : Cet where
{values}

def forced (c : Cet) : Nat :=
  {result}

/-- Successful empty-iterator path from merge through finish_stack.
The receiver of append is Metadata::default. -/
def merge (machines : List Nat) (inputs donors stack : Nat) (c : Cet) : Option Nat := do
  guard (machines.length < 2^64)
  guard (!c.pauth_report)
  guard (!(machines.any (· == {constants['EM_RISCV']})))
  guard (![{reports}].any id && !c.force_ibt)
  guard (donors == 0)
  let parsed := inputs
  let warnings ← shrinking inputs
  guard (warnings == 0)
  guard (parsed == 0)
  guard (forced c == 0 && c.isa_level == 0 && c.indirect_extern_access.isNone)
{flow}
  guard (stack == 0)
  return {output}
"""


def verify(mode_dir):
    mode_dir = Path(mode_dir)
    mode = mode_dir.name
    functions, constants = read(mode_dir)
    source = LEAN.read_text()
    want = source.split("-- MIR projection begins\n")[1].split("-- MIR projection ends")[0]
    check(project(functions, constants, mode == "checked") == want, "stale GNU property projection")
    # The hashes protect unprojected statements, type declarations, closure
    # captures, exact call arguments, branch destinations and drops.
    check(sha256("\n".join(functions.values()).encode()).hexdigest() == PINS[mode], "GNU property MIR changed")
    sort_arg, residual = (76, 139) if mode == "checked" else (74, 137)
    controls = [
        ("report", "CetReport::None", "CetReport::Warning"),
        ("riscv", "EM_RISCV", "EM_X86_64"),
        ("append", "0: bb3", "0: bb1"),
        ("stack", "0: bb7", "0: bb2"),
        ("merge", "GNU_PROPERTY_X86_FEATURE_1_IBT", "GNU_PROPERTY_X86_FEATURE_1_SHSTK"),
        ("merge", "copy (_6.12: bool)", "copy (_6.14: bool)"),
        ("merge", "move (_20.1:", "move (_20.0:"),
        ("merge", "switchInt(copy _10) -> [0:", "switchInt(copy _10) -> [1:"),
        ("parse", "from_residual(copy _16)", "from_residual(copy _17)"),
        ("parse", "0: bb17, otherwise: bb16", "0: bb16, otherwise: bb17"),
        ("parse", "::Err(move _32)", "::Ok(move _32)"),
        ("parse", "_20 = move _28", "_20 = move _29"),
        ("parse", "position: copy _3", "position: const 0_usize"),
        ("parse", ">::with::", ">::try_with::"),
        ("parse", ">::default()", ">::unreachable()"),
        ("push", "(move _4, move _5)", "(move _5, move _4)"),
        ("merge", "IndexedParallelIterator>::enumerate", "IndexedParallelIterator>::rev"),
        ("merge", ">::collect::<Vec<Result<", ">::collect::<Result<Vec<"),
        ("merge", f"sort_unstable(copy _{sort_arg})", f"reverse(copy _{sort_arg})"),
        ("merge", "Diagnostics::warn(", "Diagnostics::error("),
        ("merge", ">::sort_by_key::<FileId,", ">::sort_unstable_by_key::<FileId,"),
        ("sort", "InputSectionId::file(", "InputSectionId::section("),
        ("merge", f"from_residual(copy _{residual})", f"from_residual(copy _{residual+1})"),
    ]
    for name, old, new in controls:
        check(old in functions[name], "inactive property control")
        mutant = functions | {name: functions[name].replace(old, new)}
        try:
            changed = project(mutant, constants, mode == "checked")
        except (KeyError, ValueError):
            continue
        check(changed != want, f"accepted property mutation {old}")
    print(f"{mode}: GNU property merge, stack and {len(controls)} rejection controls passed")
