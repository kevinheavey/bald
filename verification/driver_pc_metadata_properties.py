"""Check the GNU x86-64 no-note merge slice of bin_finish in development MIR.

Call verify on each directory of --emit=mir outputs. Follow normal edges
including the report loop, check operands at the producer and consumer, and
pin the audited blocks (including erased writes and drops). The projection
retains cardinalities only on the empty paths. Trust normal return of
unrelated predicates, the language's enum discriminants, standard primitive
defaults, fresh empty maps, iterator and Rayon laws. No unwind claim.
"""

from hashlib import sha256
from pathlib import Path
import re

from proof_mir import check

LEAN = Path(__file__).with_name("DriverPcMetadataProperties.lean")
PINS = {
    "checked": "25d7d6b03b081904b1c602c03dfac954d86fa0cd1bf0853ed8b34d9d018b10aa",
    "unchecked": "0ec25b71c06d0751643bb4d35259493296f8823587ec6292de9728be31788898",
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


def walk(code, tests=()):
    """Read exactly the indicated switch operands and follow their MIR edges."""
    i, steps, remaining = 0, [], list(tests)
    while len(steps) < 180:
        c = code[i]
        steps.append(c)
        if c.endswith("return;"):
            check(not remaining, "early return")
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


def merge_path(code, checked):
    # AArch64, pauth error, RISC-V and report flags are false. Try::Continue
    # has tag zero. Empty zip is sorted. Both next calls return None. Take
    # the x86 arm, bypass the property writes, drop the live feature vector.
    locals_ = ([11, 12, 18, 43, 55, 11, 11, 94, 105, 11, 330, 11, 10, 440, 444,
                450, 11, 18, 18, 499, 43, 9, 541, 565] if checked else
               [11, 12, 18, 42, 54, 11, 11, 92, 103, 11, 328, 11, 10, 433, 437,
                443, 11, 18, 18, 489, 42, 9, 531, 555])
    moves = {2, 5, 8, 9, 11, 14, 15, 16, 20, 23}
    path = walk(code, [(("move" if i in moves else "copy") + f" _{v}", int(i in {8, 13, 24}))
                       for i, v in enumerate(locals_, 1)])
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
    out, meta, arg, props, ptr, dest = ((523, 80, 531, 532, 548, 549) if checked else (513, 78, 521, 522, 538, 539))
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
    return "\n".join(code), values["_549" if checked else "_539"]


def project(functions, constants, checked):
    f = {k: blocks(fn) for k, fn in functions.items()}
    fields = defaults(f)
    helpers(f)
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
  guard (inputs == 0)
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
    controls = [
        ("report", "CetReport::None", "CetReport::Warning"),
        ("riscv", "EM_RISCV", "EM_X86_64"),
        ("append", "0: bb3", "0: bb1"),
        ("stack", "0: bb7", "0: bb2"),
        ("merge", "GNU_PROPERTY_X86_FEATURE_1_IBT", "GNU_PROPERTY_X86_FEATURE_1_SHSTK"),
        ("merge", "copy (_6.12: bool)", "copy (_6.14: bool)"),
        ("merge", "move (_20.1:", "move (_20.0:"),
        ("merge", "switchInt(copy _10) -> [0:", "switchInt(copy _10) -> [1:"),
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
