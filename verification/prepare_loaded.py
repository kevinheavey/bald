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
CLOSURE = "{closure@crates/bald-elf-prepare/src/lib.rs:541:63: 541:73}"


def locals_of(fn, local, checked):
    check(fn.startswith("(_1: &Par, _2: &InputContext<'_>, _3: &Diagnostics, _4: &OutputTransaction, "
                        "_5: &LinkArgs<'_, '_>, _6: &mut Timer, _7: (Vec<RawInput<'_>>, &[u32]), "
                        "_8: Option<LayoutPrepopulate>) -> Result<PreparedLink<'_>, anyhow::Error> {"), "signature")
    for i, name in {
        1: "par", 2: "input_context", 4: "output_transaction", 5: "args", 6: "timer",
        8: "layout_prepopulate", 17: "cross_ref_original", 295: "raw", 296: "lto",
        297: "excluded_lto_symbols", 627: "archive_options", 783: "raw_members", 784: "has_lto",
        788: "iter", 792: "unit", 795: "cross_ref_origins", 800: "prepared", 818: "loaded",
        819: "unclaimed_ir", 832: "prepared",
    }.items():
        check(fn.count(f"debug {name} => _{local(i)};") == 1, name)
    types = {int(i): ty for i, ty in re.findall(r"let (?:mut )?_(\d+): (.*?);\n", fn)}
    expected = {
        17: "std::option::Option<std::vec::Vec<(u8, usize, u32, usize)>>",
        295: RAW, 296: "std::option::Option<bald_link_lto_plugin::Plugins<'_>>",
        297: "std::collections::HashSet<std::vec::Vec<u8>, rustc_hash::FxBuildHasher>",
        627: "bald_elf_archive_prepare::PreparationOptions<'_>",
        783: "usize", 784: "bool", 785: "(usize, bool)", 786: ITER, 787: "&" + RAW,
        788: ITER, 789: "std::option::Option<&bald_input_types::RawInput<'_>>",
        790: "&mut " + ITER, 791: "isize", 792: "&bald_input_types::RawInput<'_>", 793: "isize",
        795: "std::option::Option<std::vec::Vec<usize>>",
        796: "std::option::Option<&[(u8, usize, u32, usize)]>", 798: CLOSURE, 799: "&" + RAW,
        800: PREP, 801: "bool", 802: "usize", 803: "bool", 818: LOADED, 819: IR,
        820: f"std::ops::ControlFlow<{BREAK}, {PAIR}>", 821: f"std::result::Result<{PAIR}, anyhow::Error>",
        822: "&bald_input_storage::LinkStorage", 823: RAW, 824: "bool", 825: "bool",
        826: "bald_args_elf::OutputKind", 827: "isize", 828: BREAK, 829: PAIR, 830: "()", 831: "&str",
        832: PREP, 833: f"std::ops::ControlFlow<{BREAK}, {PREP}>",
        834: f"std::result::Result<{PREP}, anyhow::Error>", 836: "bald_input_cache_state::CacheRecorder<'_>",
        838: LOADED, 841: "std::option::Option<bald_output_prepopulate::LayoutPrepopulate>",
        842: "isize", 843: BREAK, 844: PREP, 845: IR, 989: "&bald_args_elf::ElfArgs",
    }
    if checked:
        expected[794] = "(usize, bool)"
    expected[797] = "&" + expected[17]
    for dest, src in [(835, 822), (837, 627), (839, 296), (840, 297), (990, 989)]:
        expected[dest] = expected[src]
    for i, ty in expected.items():
        check(types.get(local(i)) == ty, f"local _{local(i)} expected {ty}")


def caller(mir, checked):
    fn = one(r"^fn prepare_link_expanded(\(.*?)^\}", mir)
    blocks = {int(i): compact(body) for i, body in
              re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", fn, re.S | re.M)}

    # Translate the expected block numbers only. Without overflow checks
    # rustc omits _794 and bb506 and shares more of the cleanup ladders.
    def local(i):
        return i if checked or i < 795 else i - 1

    def bb(i):
        if i == 847 and not checked:
            return 831
        return i if checked or i < 507 else i - 1

    def exact(i, pattern):
        expected = re.sub(r"\b_(\d+)\b", lambda m: f"_{local(int(m[1]))}", compact(pattern))
        expected = re.sub(r"\bbb(\d+)\b", lambda m: f"bb{bb(int(m[1]))}", expected)
        code = blocks.get(bb(i))
        check(code == expected, f"unexpected bb{bb(i)}: {code}")
        return code

    locals_of(fn, local, checked)
    exact(13, "unreachable;")
    exact(498, """
        _785 = (const 0_usize, const false);
        _783 = copy (_785.0: usize); _784 = copy (_785.1: bool);
        _787 = &_295;
        _786 = <&Vec<RawInput<'_>> as IntoIterator>::into_iter(move _787) -> [return: bb499, unwind: bb757];
    """)
    exact(499, "_788 = move _786; goto -> bb500;")
    exact(500, "_790 = &mut _788; _789 = <std::slice::Iter<'_, RawInput<'_>> as Iterator>::next(copy _790) "
               "-> [return: bb501, unwind: bb757];")
    exact(501, "_791 = discriminant(_789); switchInt(move _791) -> [0: bb503, 1: bb502, otherwise: bb13];")
    tags = exact(502, """
        _792 = copy ((_789 as Some).0: &bald_input_types::RawInput<'_>);
        _793 = discriminant((*_792));
        switchInt(move _793) -> [0: bb500, 1: bb504, 2: bb505, 3: bb500, otherwise: bb13];
    """)
    exact(503, "_797 = &_17; _796 = Option::<Vec<(u8, usize, u32, usize)>>::as_deref(move _797) "
               "-> [return: bb507, unwind: bb757];")
    exact(504, "_784 = const true; goto -> bb500;")
    if checked:
        exact(505, """
            _794 = AddWithOverflow(copy _783, const 1_usize);
            assert(!move (_794.1: bool), "attempt to compute `{} + {}`, which would overflow",
                   copy _783, const 1_usize) -> [success: bb506, unwind: bb757];
        """)
        exact(506, "_783 = move (_794.0: usize); goto -> bb500;")
        add = "if s.1 + 1 < 2^64 then some (s.1 + 1, s.2) else none"
    else:
        exact(505, "_783 = Add(copy _783, const 1_usize); goto -> bb500;")
        add = "some ((s.1 + 1) % 2^64, s.2)"
    effects = {"500": "some s", "504": "some (s.1, true)", "505": add}
    variants = ["Object", "Lto", "Member", "Dso"]
    arms = "\n".join(f"    | .{variants[int(tag)]} _ => {effects[target]}"
                     for tag, target in re.findall(r"(\d+): bb(\d+)", tags))
    exact(507, "_799 = &_295; _798 = " + CLOSURE + " { raw: move _799 }; "
          "_795 = Option::<&[(u8, usize, u32, usize)]>::map::<Vec<usize>, " + CLOSURE +
          ">(move _796, move _798) -> [return: bb508, unwind: bb757];")
    exact(508, """
        _1034 = const true; _802 = copy _783; _803 = copy _784;
        _801 = ExtractionPolicy::direct_raw_members(const bald_performance_policy::extraction::PRODUCTION,
          move _802, move _803) -> [return: bb509, unwind: bb755];
    """)
    exact(509, "switchInt(move _801) -> [0: bb518, otherwise: bb510];")
    exact(510, '_805 = const "parse"; _804 = Timer::phase(copy _6, move _805) -> [return: bb511, unwind: bb755];')
    exact(511, "_808 = InputContext::<'_>::storage(copy _2) -> [return: bb512, unwind: bb755];")
    exact(512, "_809 = InputContext::<'_>::cache_recorder(copy _2) -> [return: bb513, unwind: bb755];")
    exact(513, """
        _996 = const false; _810 = move _627; _1042 = const false; _811 = move _295;
        _998 = const false; _812 = move _296; _997 = const false; _813 = move _297;
        _1008 = const false; _814 = move _8;
        _807 = prepare_raw(copy _1, copy _808, move _809, copy _4, move _810, copy _6,
                           move _811, move _812, move _813, move _814) -> [return: bb514, unwind: bb755];
    """)
    exact(518, "_822 = InputContext::<'_>::storage(copy _2) -> [return: bb519, unwind: bb755];")
    exact(519, """
        _1042 = const false; _1033 = const true; _823 = move _295;
        _989 = no_retag copy ((*_5).1: &bald_args_elf::ElfArgs);
        _824 = copy (((*_989).2: bald_args_elf::LinkingArgs).21: bool);
        _990 = no_retag copy ((*_5).1: &bald_args_elf::ElfArgs);
        _826 = copy ((*_990).0: bald_args_elf::OutputKind);
        _825 = bald_args_elf::OutputKind::is_relocatable(move _826) -> [return: bb520, unwind: bb753];
    """)
    partial = exact(520, "_1033 = const false; _821 = materialize_partial(copy _1, copy _822, move _823, "
                    "move _824, move _825) -> [return: bb521, unwind: bb753];")
    exact(521, "_1033 = const false; _820 = <Result<(Vec<LoadedFile<'_>>, Option<Box<Vec<usize>>>), "
               "anyhow::Error> as Try>::branch(move _821) -> [return: bb522, unwind: bb755];")
    exact(522, "_827 = discriminant(_820); switchInt(move _827) -> [0: bb523, 1: bb524, otherwise: bb13];")
    exact(523, f"""
        _829 = move ((_820 as Continue).0: {PAIR}); _1032 = const true;
        _818 = copy (_829.0: {LOADED}); _1031 = const true; _819 = copy (_829.1: {IR});
        _831 = const "parse"; _830 = Timer::phase(copy _6, move _831) -> [return: bb525, unwind: bb750];
    """)
    residual = "_0 = <Result<PreparedLink<'_>, anyhow::Error> as FromResidual<Result<!, anyhow::Error>>>::from_residual"
    exact(524, f"_828 = move ((_820 as Break).0: {BREAK}); {residual}(copy _828) -> [return: bb847, unwind: bb755];")
    exact(525, "_835 = InputContext::<'_>::storage(copy _2) -> [return: bb526, unwind: bb750];")
    exact(526, "_836 = InputContext::<'_>::cache_recorder(copy _2) -> [return: bb527, unwind: bb750];")
    loaded = exact(527, """
        _996 = const false; _837 = move _627; _1032 = const false; _838 = move _818;
        _998 = const false; _839 = move _296; _997 = const false; _840 = move _297;
        _1008 = const false; _841 = move _8;
        _834 = prepare_loaded(copy _1, copy _835, move _836, copy _4, move _837, copy _6,
                              move _838, move _839, move _840, move _841) -> [return: bb528, unwind: bb750];
    """)
    exact(528, "_833 = <Result<PreparedLink<'_>, anyhow::Error> as Try>::branch(move _834) "
               "-> [return: bb529, unwind: bb750];")
    exact(529, "_842 = discriminant(_833); switchInt(move _842) -> [0: bb530, 1: bb531, otherwise: bb13];")
    exact(530, f"_844 = move ((_833 as Continue).0: {PREP}); _832 = move _844; _1031 = const false; "
          f"_845 = move _819; drop((_832.12: {IR})) -> [return: bb533, unwind: bb534];")
    exact(531, f"_843 = move ((_833 as Break).0: {BREAK}); {residual}(copy _843) -> [return: bb532, unwind: bb750];")
    exact(532, "drop(_819) -> [return: bb577, unwind: bb619];")
    flags = " ".join(f"_{i} = const true;" for i in range(1011, 1031))
    exact(533, f"(_832.12: {IR}) = move _845; {flags} _800 = move _832; "
          "_1031 = const false; _1032 = const false; goto -> bb535;")

    # Confirm the outer prepared is the one used at the join.
    exact(535, """
        _1034 = const false; _847 = move _795;
        _848 = &mut (_800.19: std::option::Option<std::vec::Vec<usize>>);
        _994 = const true; _846 = (move _847, move _848);
        _850 = discriminant((_846.0: std::option::Option<std::vec::Vec<usize>>));
        switchInt(move _850) -> [1: bb536, 0: bb656, otherwise: bb13];
    """)

    def arguments(code, callee, bindings):
        names = {local(i): term for i, term in bindings.items()}
        operands = one(callee + r"\(([^)]+)\)", code)
        return " ".join(names[int(arg)] for arg in re.findall(r"_(\d+)", operands))

    mat = arguments(partial, "materialize_partial", {
        1: "f.par", 822: "(.storage f.input_context)", 823: "raw", 824: "f.ld_lld",
        825: "(is_relocatable f.output_kind)",
    })
    prep = arguments(loaded, "prepare_loaded", {
        1: "f.par", 835: "(.storage f.input_context)", 836: "(.cache_recorder f.input_context)",
        4: "f.output_transaction", 837: "f.archive_options", 6: "f.timer", 838: "pair.1",
        839: "f.lto", 840: "f.excluded_lto_symbols", 841: "f.layout_prepopulate",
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
            return re.sub(r"\b_(\d+)\b", lambda m: f"_{int(m[1]) - (int(m[1]) > 794)}", s)
        reject(read, fn, mode(old), mode(new))

    change("_785 = (const 0_usize, const false)", "_785 = (const 1_usize, const false)")
    change("_787 = &_295;", "_787 = &_148;")
    change("0: bb500, 1: bb504", "0: bb504, 1: bb500")
    change("_784 = const true;", "_784 = const false;")
    change("_802 = copy _783;", "_802 = const 0_usize;")
    change("extraction::PRODUCTION, move _802", "extraction::TEST, move _802")
    raw, partial = (510, 518) if checked else (509, 517)
    change(f"0: bb{partial}, otherwise: bb{raw}", f"0: bb{raw}, otherwise: bb{partial}")
    change("_823 = move _295;", "_823 = move _148;")
    change("_824 = copy (((*_989).2: bald_args_elf::LinkingArgs).21: bool);", "_824 = const false;")
    change("move _823, move _824, move _825)", "move _823, move _825, move _824)")
    change("is_relocatable(move _826)", "is_shared(move _826)")
    change("let mut _825: bool;", "let mut _825: u8;")
    change("as Try>::branch(move _821)", "as Try>::branch(move _820)")
    change("_818 = copy (_829.0:", "_818 = copy (_829.1:")
    change('_831 = const "parse";', '_831 = const "lto";')
    change("_835 = InputContext::<'_>::storage(copy _2)", "_835 = InputContext::<'_>::storage(copy _3)")
    change("_838 = move _818;", "_838 = move _823;")
    change("move _839, move _840, move _841)", "move _840, move _839, move _841)")
    change("as Try>::branch(move _834)", "as Try>::branch(move _807)")
    change("_845 = move _819;", "_845 = const None;")
    change(f"(_832.12: {IR}) = move _845;\n        _1011", "_1011")
    change("_800 = move _832;", "_800 = move _817;")
    change("_848 = &mut (_800.19:", "_848 = &mut (_832.19:")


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
