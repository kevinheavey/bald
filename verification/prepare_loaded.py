"""Extract the prepare_link_expanded dispatch from pinned development MIR.

Run python3 verification/prepare_loaded.py with the repository Lean on PATH.
The recognizer covers complete normal blocks from loop initialization up to
the join, stopping at prepare_raw on the other arm and FromResidual on errors.
Trust rustc, shared Vec iteration, Option and Try, and normal completion of
the incidental cross-reference map, accessors, phase and drops. No semantics
of materialize_partial or prepare_loaded are built in.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile

from proof_mir import ROOT, check, emit_mir


def one(pattern, text):
    hits = re.findall(pattern, text, re.M | re.S)
    check(len(hits) == 1, f"expected exactly one {pattern}")
    return hits[0]


def compact(text):
    return " ".join(text.split())


def layout(crate, kind, name, file="lib.rs"):
    # MIR identifies fields and variants numerically. Only accept plain
    # declarations in order, with no cfg, explicit discriminants or macros.
    src = (ROOT / "crates" / f"bald-{crate}" / "src" / file).read_text()
    body = one(r"^pub " + kind + " " + name + r"(?:<[^\n]+>)? \{\n(.*?)^\}", src)
    fields = []
    for line in body.splitlines():
        line = line.split("//")[0].strip()
        if line:
            pattern = (r"(\w+)(?:\([^=;!]+\))?," if kind == "enum" else
                       r"(?:pub )?(\w+): [^;!=]+,")
            item = re.fullmatch(pattern, line)
            check(item, f"unrecognized {name} declaration: {line}")
            fields.append(item[1])
    return fields


def declarations():
    check(layout("input-types", "enum", "RawInput") == ["Object", "Lto", "Member", "Dso"], "raw tags")
    check(layout("args-elf", "enum", "OutputKind") == ["Executable", "Pie", "Shared", "Relocatable"],
          "output tags")
    for crate, name, slot, field in [
        ("args-elf", "LinkArgs", 1, "elf"), ("args-elf", "ElfArgs", 0, "output_kind"),
        ("args-elf", "ElfArgs", 2, "linking"), ("args-elf", "LinkingArgs", 21, "ld_lld"),
        ("elf-driver-state", "PreparedLink", 12, "unclaimed_ir"),
    ]:
        check(layout(crate, "struct", name)[slot] == field, field)
    check(layout("performance-policy", "struct", "ExtractionPolicy", "extraction.rs")[1]
          == "direct_raw_min_members", "policy field")
    # rustc prints just the leaf names of these imports at their call sites.
    src = (ROOT / "crates/bald-elf-prepare/src/lib.rs").read_text()
    for binding in ["use bald_input_materialize as input_materialize;",
                    "input_materialize::materialize_partial(", "bald_elf_archive_prepare::prepare_loaded(",
                    "bald_elf_archive_prepare::prepare_raw("]:
        check(src.count(binding) == 1, binding)


def policy(mir):
    const = one(r"^const extraction::PRODUCTION: ExtractionPolicy = \{(.*?)^\}", mir)
    threshold = one(r"^        _0 = ExtractionPolicy \{ lazy_shard_min_definitions: move _1, "
                    r"direct_raw_min_members: const (\d+)_usize, parsed_spawn_min_extracted_bytes: move _4, "
                    r"parsed_spawn_min_member_bytes: move _7, eager_resolution_min_symbols: move _10, "
                    r"parallel_seed_min_entries: move _13, parallel_dso_seed_min_names: move _16 \};$", const)
    check(len(re.findall(r"\b_0\b", const)) == 2 and const.count("return;") == 1, "PRODUCTION result")
    body = one(r"^fn extraction::<impl at [^\n]+>::direct_raw_members(.*?)^\}", mir)
    check(compact(body) == compact("""
        (_1: ExtractionPolicy, _2: usize, _3: bool) -> bool {
        debug self => _1; debug members => _2; debug has_lto => _3;
        let mut _0: bool; let mut _4: bool; let mut _5: usize;
        bb0: { _5 = copy (_1.1: usize); _4 = Ge(copy _2, move _5);
               switchInt(move _4) -> [0: bb2, otherwise: bb1]; }
        bb1: { _0 = Not(copy _3); goto -> bb3; }
        bb2: { _0 = const false; goto -> bb3; }
        bb3: { return; }"""), "direct_raw_members")
    return f"""
def direct_raw_min_members : Nat := {threshold}

def direct_raw_members (members : Nat) (has_lto : Bool) : Bool :=
  if members ≥ direct_raw_min_members then !has_lto else false
"""


def output_kind(mir):
    bodies = re.findall(r"^fn <impl at [^\n]+>::is_relocatable(.*?)^\}", mir, re.M | re.S)
    check(len(bodies) == 2 and bodies[0] == bodies[1], "runtime and CTFE is_relocatable")
    check(compact(bodies[0]) == compact("""
        (_1: OutputKind) -> bool { debug self => _1; let mut _0: bool; let mut _2: u8;
        scope 1 { }
        bb0: { _2 = discriminant(_1); switchInt(move _2) -> [3: bb2, otherwise: bb1]; }
        bb1: { _0 = const false; goto -> bb3; }
        bb2: { _0 = const true; goto -> bb3; }
        bb3: { return; }"""), "is_relocatable")
    return """
def is_relocatable : OutputKind → Bool
  | .Relocatable => true
  | _ => false
"""


RAW = "std::vec::Vec<bald_input_types::RawInput<'_>>"
ITER = "std::slice::Iter<'_, bald_input_types::RawInput<'_>>"
LOADED = "std::vec::Vec<bald_input_types::LoadedFile<'_>>"
IR = "std::option::Option<std::boxed::Box<std::vec::Vec<usize>>>"
PAIR = f"({LOADED}, {IR})"
PREP = "bald_elf_driver_state::PreparedLink<'_>"
BREAK = "std::result::Result<!, anyhow::Error>"
CLOSURE = "{closure@crates/bald-elf-prepare/src/lib.rs:547:63: 547:73}"


def locals_of(fn, local, checked):
    check(fn.startswith("(_1: &Par, _2: &InputContext<'_>, _3: &Diagnostics, _4: &OutputTransaction, "
                        "_5: &LinkArgs<'_, '_>, _6: &mut Timer, _7: (Vec<RawInput<'_>>, &[u32]), "
                        "_8: Option<LayoutPrepopulate>) -> Result<PreparedLink<'_>, anyhow::Error> {"), "signature")
    for i, name in {
        1: "par", 2: "input_context", 4: "output_transaction", 5: "args", 6: "timer",
        8: "layout_prepopulate", 17: "cross_ref_original", 300: "raw", 301: "lto",
        302: "excluded_lto_symbols", 632: "archive_options", 788: "raw_members", 789: "has_lto",
        793: "iter", 797: "unit", 800: "cross_ref_origins", 805: "prepared", 823: "loaded",
        824: "unclaimed_ir", 837: "prepared",
    }.items():
        check(fn.count(f"debug {name} => _{local(i)};") == 1, name)
    types = {int(i): ty for i, ty in re.findall(r"let (?:mut )?_(\d+): (.*?);\n", fn)}
    expected = {
        17: "std::option::Option<std::vec::Vec<(u8, usize, u32, usize)>>",
        300: RAW, 301: "std::option::Option<bald_link_lto_plugin::Plugins<'_>>",
        302: "std::collections::HashSet<std::vec::Vec<u8>, rustc_hash::FxBuildHasher>",
        632: "bald_elf_archive_prepare::PreparationOptions<'_>",
        788: "usize", 789: "bool", 790: "(usize, bool)", 791: ITER, 792: "&" + RAW,
        793: ITER, 794: "std::option::Option<&bald_input_types::RawInput<'_>>",
        795: "&mut " + ITER, 796: "isize", 797: "&bald_input_types::RawInput<'_>", 798: "isize",
        800: "std::option::Option<std::vec::Vec<usize>>",
        801: "std::option::Option<&[(u8, usize, u32, usize)]>", 803: CLOSURE, 804: "&" + RAW,
        805: PREP, 806: "bool", 807: "usize", 808: "bool", 823: LOADED, 824: IR,
        825: f"std::ops::ControlFlow<{BREAK}, {PAIR}>", 826: f"std::result::Result<{PAIR}, anyhow::Error>",
        827: "&bald_input_storage::LinkStorage", 828: RAW, 829: "bool", 830: "bool",
        831: "bald_args_elf::OutputKind", 832: "isize", 833: BREAK, 834: PAIR, 835: "()", 836: "&str",
        837: PREP, 838: f"std::ops::ControlFlow<{BREAK}, {PREP}>",
        839: f"std::result::Result<{PREP}, anyhow::Error>", 841: "bald_input_cache_state::CacheRecorder<'_>",
        843: LOADED, 846: "std::option::Option<bald_output_prepopulate::LayoutPrepopulate>",
        847: "isize", 848: BREAK, 849: PREP, 850: IR, 994: "&bald_args_elf::ElfArgs",
    }
    if checked:
        expected[799] = "(usize, bool)"
    expected[802] = "&" + expected[17]
    for dest, src in [(840, 827), (842, 632), (844, 301), (845, 302), (995, 994)]:
        expected[dest] = expected[src]
    for i, ty in expected.items():
        check(types.get(local(i)) == ty, f"local _{local(i)} expected {ty}")


def caller(mir, checked):
    fn = one(r"^fn prepare_link_expanded(\(.*?)^\}", mir)
    blocks = {int(i): compact(body) for i, body in
              re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", fn, re.S | re.M)}

    # Translate the expected block numbers only. Without overflow checks
    # rustc omits _799 and bb509 and shares more of the cleanup ladders.
    def local(i):
        return i if checked or i < 800 else i - 1

    def bb(i):
        if i == 851 and not checked:
            return 835
        return i if checked or i < 510 else i - 1

    def exact(i, pattern):
        expected = re.sub(r"\b_(\d+)\b", lambda m: f"_{local(int(m[1]))}", compact(pattern))
        expected = re.sub(r"\bbb(\d+)\b", lambda m: f"bb{bb(int(m[1]))}", expected)
        code = blocks.get(bb(i))
        check(code == expected, f"unexpected bb{bb(i)}: {code}")
        return code

    locals_of(fn, local, checked)
    exact(13, "unreachable;")
    exact(501, """
        _790 = (const 0_usize, const false);
        _788 = copy (_790.0: usize); _789 = copy (_790.1: bool);
        _792 = &_300;
        _791 = <&Vec<RawInput<'_>> as IntoIterator>::into_iter(move _792) -> [return: bb502, unwind: bb760];
    """)
    exact(502, "_793 = move _791; goto -> bb503;")
    exact(503, "_795 = &mut _793; _794 = <std::slice::Iter<'_, RawInput<'_>> as Iterator>::next(copy _795) "
               "-> [return: bb504, unwind: bb760];")
    exact(504, "_796 = discriminant(_794); switchInt(move _796) -> [0: bb506, 1: bb505, otherwise: bb13];")
    tags = exact(505, """
        _797 = copy ((_794 as Some).0: &bald_input_types::RawInput<'_>);
        _798 = discriminant((*_797));
        switchInt(move _798) -> [0: bb503, 1: bb507, 2: bb508, 3: bb503, otherwise: bb13];
    """)
    exact(506, "_802 = &_17; _801 = Option::<Vec<(u8, usize, u32, usize)>>::as_deref(move _802) "
               "-> [return: bb510, unwind: bb760];")
    exact(507, "_789 = const true; goto -> bb503;")
    if checked:
        exact(508, """
            _799 = AddWithOverflow(copy _788, const 1_usize);
            assert(!move (_799.1: bool), "attempt to compute `{} + {}`, which would overflow",
                   copy _788, const 1_usize) -> [success: bb509, unwind: bb760];
        """)
        exact(509, "_788 = move (_799.0: usize); goto -> bb503;")
        add = "if s.1 + 1 < 2^64 then some (s.1 + 1, s.2) else none"
    else:
        exact(508, "_788 = Add(copy _788, const 1_usize); goto -> bb503;")
        add = "some ((s.1 + 1) % 2^64, s.2)"
    effects = {"503": "some s", "507": "some (s.1, true)", "508": add}
    variants = ["Object", "Lto", "Member", "Dso"]
    arms = "\n".join(f"    | .{variants[int(tag)]} _ => {effects[target]}"
                     for tag, target in re.findall(r"(\d+): bb(\d+)", tags))
    exact(510, "_804 = &_300; _803 = " + CLOSURE + " { raw: move _804 }; "
          "_800 = Option::<&[(u8, usize, u32, usize)]>::map::<Vec<usize>, " + CLOSURE +
          ">(move _801, move _803) -> [return: bb511, unwind: bb760];")
    exact(511, """
        _1039 = const true; _807 = copy _788; _808 = copy _789;
        _806 = ExtractionPolicy::direct_raw_members(const bald_performance_policy::extraction::PRODUCTION,
          move _807, move _808) -> [return: bb512, unwind: bb758];
    """)
    exact(512, "switchInt(move _806) -> [0: bb521, otherwise: bb513];")
    exact(513, '_810 = const "parse"; _809 = Timer::phase(copy _6, move _810) -> [return: bb514, unwind: bb758];')
    exact(514, "_813 = InputContext::<'_>::storage(copy _2) -> [return: bb515, unwind: bb758];")
    exact(515, "_814 = InputContext::<'_>::cache_recorder(copy _2) -> [return: bb516, unwind: bb758];")
    exact(516, """
        _1001 = const false; _815 = move _632; _1047 = const false; _816 = move _300;
        _1003 = const false; _817 = move _301; _1002 = const false; _818 = move _302;
        _1013 = const false; _819 = move _8;
        _812 = prepare_raw(copy _1, copy _813, move _814, copy _4, move _815, copy _6,
                           move _816, move _817, move _818, move _819) -> [return: bb517, unwind: bb758];
    """)
    exact(521, "_827 = InputContext::<'_>::storage(copy _2) -> [return: bb522, unwind: bb758];")
    exact(522, """
        _1047 = const false; _1038 = const true; _828 = move _300;
        _994 = no_retag copy ((*_5).1: &bald_args_elf::ElfArgs);
        _829 = copy (((*_994).2: bald_args_elf::LinkingArgs).21: bool);
        _995 = no_retag copy ((*_5).1: &bald_args_elf::ElfArgs);
        _831 = copy ((*_995).0: bald_args_elf::OutputKind);
        _830 = bald_args_elf::OutputKind::is_relocatable(move _831) -> [return: bb523, unwind: bb756];
    """)
    partial = exact(523, "_1038 = const false; _826 = materialize_partial(copy _1, copy _827, move _828, "
                    "move _829, move _830) -> [return: bb524, unwind: bb756];")
    exact(524, "_1038 = const false; _825 = <Result<(Vec<LoadedFile<'_>>, Option<Box<Vec<usize>>>), "
               "anyhow::Error> as Try>::branch(move _826) -> [return: bb525, unwind: bb758];")
    exact(525, "_832 = discriminant(_825); switchInt(move _832) -> [0: bb526, 1: bb527, otherwise: bb13];")
    exact(526, f"""
        _834 = move ((_825 as Continue).0: {PAIR}); _1037 = const true;
        _823 = copy (_834.0: {LOADED}); _1036 = const true; _824 = copy (_834.1: {IR});
        _836 = const "parse"; _835 = Timer::phase(copy _6, move _836) -> [return: bb528, unwind: bb753];
    """)
    residual = "_0 = <Result<PreparedLink<'_>, anyhow::Error> as FromResidual<Result<!, anyhow::Error>>>::from_residual"
    exact(527, f"_833 = move ((_825 as Break).0: {BREAK}); {residual}(copy _833) -> [return: bb851, unwind: bb758];")
    exact(528, "_840 = InputContext::<'_>::storage(copy _2) -> [return: bb529, unwind: bb753];")
    exact(529, "_841 = InputContext::<'_>::cache_recorder(copy _2) -> [return: bb530, unwind: bb753];")
    loaded = exact(530, """
        _1001 = const false; _842 = move _632; _1037 = const false; _843 = move _823;
        _1003 = const false; _844 = move _301; _1002 = const false; _845 = move _302;
        _1013 = const false; _846 = move _8;
        _839 = prepare_loaded(copy _1, copy _840, move _841, copy _4, move _842, copy _6,
                              move _843, move _844, move _845, move _846) -> [return: bb531, unwind: bb753];
    """)
    exact(531, "_838 = <Result<PreparedLink<'_>, anyhow::Error> as Try>::branch(move _839) "
               "-> [return: bb532, unwind: bb753];")
    exact(532, "_847 = discriminant(_838); switchInt(move _847) -> [0: bb533, 1: bb534, otherwise: bb13];")
    exact(533, f"_849 = move ((_838 as Continue).0: {PREP}); _837 = move _849; _1036 = const false; "
          f"_850 = move _824; drop((_837.12: {IR})) -> [return: bb536, unwind: bb537];")
    exact(534, f"_848 = move ((_838 as Break).0: {BREAK}); {residual}(copy _848) -> [return: bb535, unwind: bb753];")
    exact(535, "drop(_824) -> [return: bb580, unwind: bb622];")
    flags = " ".join(f"_{i} = const true;" for i in range(1016, 1036))
    exact(536, f"(_837.12: {IR}) = move _850; {flags} _805 = move _837; "
          "_1036 = const false; _1037 = const false; goto -> bb538;")

    # Confirm the outer prepared is the one used at the join.
    exact(538, """
        _1039 = const false; _852 = move _800;
        _853 = &mut (_805.19: std::option::Option<std::vec::Vec<usize>>);
        _999 = const true; _851 = (move _852, move _853);
        _855 = discriminant((_851.0: std::option::Option<std::vec::Vec<usize>>));
        switchInt(move _855) -> [1: bb539, 0: bb659, otherwise: bb13];
    """)

    def arguments(code, callee, bindings):
        names = {local(i): term for i, term in bindings.items()}
        operands = one(callee + r"\(([^)]+)\)", code)
        return " ".join(names[int(arg)] for arg in re.findall(r"_(\d+)", operands))

    mat = arguments(partial, "materialize_partial", {
        1: "f.par", 827: "(.storage f.input_context)", 828: "raw", 829: "f.ld_lld",
        830: "(is_relocatable f.output_kind)",
    })
    prep = arguments(loaded, "prepare_loaded", {
        1: "f.par", 840: "(.storage f.input_context)", 841: "(.cache_recorder f.input_context)",
        4: "f.output_transaction", 842: "f.archive_options", 6: "f.timer", 843: "pair.1",
        844: "f.lto", 845: "f.excluded_lto_symbols", 846: "f.layout_prepopulate",
    })
    return f"""
variable {{A B H P : Type}}

def scan (raw : List (RawInput A)) : Option (Nat × Bool) :=
  raw.foldlM (fun s unit =>
    match unit with
{arms}) (0, false)

def prepare_link_expanded (f : Frame H) (raw : List (RawInput A)) :
    Option (Dispatch H A B P) := do
  let s ← scan raw
  if direct_raw_members s.1 s.2 then return .rawBranch
  return .materialize_partial {mat} fun result =>
    match result with
    | none => .residual
    | some pair =>
      .phase f.timer "parse" <|
      .prepare_loaded {prep} fun outcome =>
        match outcome with
        | none => none
        | some p => some {{ p with unclaimed_ir := pair.2 }}

end DriverPrepareLoaded
"""


def reject(read, text, old, new, count=1):
    check(text.count(old) == count, f"stale control: {old}")
    try:
        read(text.replace(old, new))
    except ValueError:
        return
    raise ValueError(f"accepted mutation: {old} -> {new}")


def controls(fn, extraction, args, checked):
    extraction = (one(r"^const extraction::PRODUCTION: .*?^\}", extraction) + "\n" +
                  one(r"^fn extraction::<impl at [^\n]+>::direct_raw_members.*?^\}", extraction))
    args = "\n".join(re.findall(r"^fn <impl at [^\n]+>::is_relocatable.*?^\}", args, re.M | re.S))
    policy(extraction)
    output_kind(args)
    reject(policy, extraction, "Ge(copy _2, move _5)", "Gt(copy _2, move _5)")
    reject(policy, extraction, "_0 = Not(copy _3);", "_0 = copy _3;")
    reject(output_kind, args, "switchInt(move _2) -> [3: bb2, otherwise: bb1];",
           "switchInt(move _2) -> [2: bb2, otherwise: bb1];", 2)

    def read(text):
        caller(text, checked)

    def change(old, new):
        def mode(s):
            if checked:
                return s
            return re.sub(r"\b_(\d+)\b", lambda m: f"_{int(m[1]) - (int(m[1]) > 799)}", s)
        reject(read, fn, mode(old), mode(new))

    change("_790 = (const 0_usize, const false)", "_790 = (const 1_usize, const false)")
    change("_792 = &_300;", "_792 = &_148;")
    change("0: bb503, 1: bb507", "0: bb507, 1: bb503")
    change("_789 = const true;", "_789 = const false;")
    change("_807 = copy _788;", "_807 = const 0_usize;")
    change("extraction::PRODUCTION, move _807", "extraction::TEST, move _807")
    raw, partial = (513, 521) if checked else (512, 520)
    change(f"0: bb{partial}, otherwise: bb{raw}", f"0: bb{raw}, otherwise: bb{partial}")
    change("_828 = move _300;", "_828 = move _148;")
    change("_829 = copy (((*_994).2: bald_args_elf::LinkingArgs).21: bool);", "_829 = const false;")
    change("move _828, move _829, move _830)", "move _828, move _830, move _829)")
    change("is_relocatable(move _831)", "is_shared(move _831)")
    change("let mut _830: bool;", "let mut _830: u8;")
    change("as Try>::branch(move _826)", "as Try>::branch(move _825)")
    change("_823 = copy (_834.0:", "_823 = copy (_834.1:")
    change('_836 = const "parse";', '_836 = const "lto";')
    change("_840 = InputContext::<'_>::storage(copy _2)", "_840 = InputContext::<'_>::storage(copy _3)")
    change("_843 = move _823;", "_843 = move _828;")
    change("move _844, move _845, move _846)", "move _845, move _844, move _846)")
    change("as Try>::branch(move _839)", "as Try>::branch(move _812)")
    change("_850 = move _824;", "_850 = const None;")
    change(f"(_837.12: {IR}) = move _850;\n        _1016", "_1016")
    change("_805 = move _837;", "_805 = move _822;")
    change("_853 = &mut (_805.19:", "_853 = &mut (_837.19:")


def verify(directory, generated):
    names = ["DriverPrepareLoaded" + suffix for suffix in ("Types", "Mir", "", "Controls")]
    expected = {"objects", "production", "ordinary", "assignment", "flags", "boundary", "overwrite"}
    audits = set()
    for name in names:
        path = directory / f"{name}.lean"
        path.write_text(generated if name.endswith("Mir") else (ROOT / "verification" / path.name).read_text())
        run = subprocess.run(["lean", "-DwarningAsError=true", "-o", name + ".olean", path.name],
                             cwd=directory, env=dict(os.environ, LEAN_PATH=str(directory)),
                             text=True, stdout=subprocess.PIPE)
        print(run.stdout, end="")
        run.check_returncode()
        for lemma, axioms in re.findall(r"^'DriverPrepareLoaded\.(\w+)' (?:does not depend on any axioms|"
                                        r"depends on axioms: \[(.*?)\])$", run.stdout, re.M):
            check(not axioms or set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, lemma)
            audits.add(lemma)
    check(audits == expected, "incomplete axiom audit")


def main():
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], check=True)
    version = subprocess.check_output(["rustc", "-vV"], cwd=ROOT, text=True)
    check("commit-hash: 0ef1bc386059596dada8fb65b50425aab2ea637a" in version, "expected pinned rustc")
    declarations()
    # Never consume another profile's cached MIR. Use a fresh emit path
    # even for warm builds and compile the Lean modules in isolation.
    os.environ.pop("BALD_MIR_DIR", None)
    for checked in (True, False):
        mode = str(checked).lower()
        os.environ.update(CARGO_PROFILE_DEV_OVERFLOW_CHECKS=mode, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=mode)
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            files = []
            for crate in ("elf-prepare", "performance-policy", "args-elf"):
                path = directory / (crate + ".mir")
                emit_mir("bald-" + crate, path)
                files.append(path.read_text())
            fn, extraction, args = files
            generated = ("import DriverPrepareLoadedTypes\nnamespace DriverPrepareLoaded\n"
                         + policy(extraction) + output_kind(args) + caller(fn, checked))
            controls(fn, extraction, args, checked)
            verify(directory, generated)
            print(f"prepare_link_expanded: overflow and debug assertions {mode}, controls passed")


if __name__ == "__main__":
    main()
