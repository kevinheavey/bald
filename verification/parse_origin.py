"""Run with python3 verification/parse_origin.py and the pinned Lean on PATH.

Read the origin slice of development MIR. Reject changes to the recognized
control flow and operands. Emit the word operations into a temporary module.
The allocator, Option.map, Result.map_err and Try have their usual Rust
semantics. Everything before object construction can refuse or divert to IR.
"""
import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path

from proof_mir import ROOT, check, emit_mir


def body(mir, name):
    matches = re.findall(r"^fn (?:<impl at [^\n]+>::)?" + re.escape(name) +
                         r"\([^\n]*\{(.*?)^\}", mir, re.M | re.S)
    check(len(matches) == 1, f"expected one {name}")
    return matches[0]


def blocks(fn):
    return {int(i): " ".join(code.split()) for i, code in
            re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", fn, re.S | re.M)}


def exact(code, pattern):
    # Only word literals vary. Pass those to Lean, including the guard.
    pattern = re.escape(pattern).replace("WORD", r"(\d+)")
    match = re.fullmatch(pattern, code)
    check(match, f"unrecognized origin MIR: {code}")
    return match.groups()


def operations(mir):
    default = blocks(body(mir, "default"))
    for i in range(3):
        exact(default[i], f"_{i+1} = <u32 as Default>::default() -> [return: bb{i+1}, unwind continue];")
    exact(default[3], "_0 = Origin { archive_name_len: move _1, rank: move _2, extraction_order: move _3 }; return;")
    native = blocks(body(mir, "with_native"))
    low, = exact(native[0], "_4 = copy (_1.0: u32); _3 = BitAnd(move _4, const WORD_u32); "
                 "switchInt(copy _2) -> [0: bb2, otherwise: bb1];")
    yes, = exact(native[1], "_5 = const WORD_u32; goto -> bb3;")
    no, = exact(native[2], "_5 = const WORD_u32; goto -> bb3;")
    exact(native[3], "(_1.0: u32) = BitOr(move _3, move _5); _0 = copy _1; return;")
    mask, = exact(blocks(body(mir, "archive_name_len"))[0],
                  "_2 = copy (_1.0: u32); _0 = BitAnd(move _2, const WORD_u32); return;")
    archive = blocks(body(mir, "with_archive_name_len"))
    limit, = exact(archive[0], "_3 = Lt(copy _2, const WORD_u32); switchInt(move _3) -> [0: bb2, otherwise: bb1];")
    high, = exact(archive[1], "_8 = copy (_1.0: u32); _7 = BitAnd(move _8, const WORD_u32); "
                  "_6 = BitOr(copy _2, move _7); _0 = Origin { archive_name_len: move _6, "
                  "rank: copy (_1.1: u32), extraction_order: copy (_1.2: u32) }; return;")
    exact(archive[2], """_5 = Arguments::<'_>::from_str(const "archive name too long") -> [return: bb3, unwind continue];""")
    exact(archive[3], "_4 = std::rt::panic_fmt(move _5) -> unwind continue;")
    exact(blocks(body(mir, "with_rank"))[0], "_0 = Origin { archive_name_len: copy (_1.0: u32), "
          "rank: copy _2, extraction_order: copy (_1.2: u32) }; return;")
    return f"""import Std
namespace ParseOrigin
abbrev Word := BitVec 32
structure Origin where
  prefixBits : Word
  rank : Word
  order : Word
  deriving DecidableEq

def archiveNameLen (o : Origin) : Word := o.prefixBits &&& {mask}
def initial : Origin := ⟨0, 0, 0⟩
def withNative (o : Origin) (n : Bool) : Origin :=
  {{ o with prefixBits := (o.prefixBits &&& {low}) ||| (if n then {yes} else {no}) }}
def withArchive (o : Origin) (len : Word) : Option Origin :=
  if len < {limit} then some ⟨len ||| (o.prefixBits &&& {high}), o.rank, o.order⟩ else none
def withRank (o : Origin) (rank : Word) : Origin := ⟨o.prefixBits, rank, o.order⟩
"""


def uses(fn, locals_, *expected):
    """Check every use, including borrows and projected writes, of the slice.
    Well-formed MIR must initialize a local before reading it. With a unique
    definition this also checks the producer along every successful path.
    """
    tracked = re.compile(r"\b_(?:" + "|".join(map(str, locals_)) + r")\b")
    lines = [line.strip().split(" -> ")[0].removesuffix(";") for line in fn.splitlines()
             if line.startswith("        ") and tracked.search(line) and
             not line.lstrip().startswith(("let ", "debug "))]
    for pattern in expected:
        hits = [line for line in lines if re.fullmatch(pattern, line)]
        check(len(hits) == 1, f"expected one {pattern}, got {hits}")
        lines.remove(hits[0])
    check(not lines, f"unexpected origin data flow: {lines}")


def successes(fn):
    # Err and FromResidual<Result<!, Error>> cannot give a successful result.
    return re.sub(r"^        _0 = (?:Result::<.*>::Err\(.*|<Result<.* as FromResidual<Result<!, "
                  r"anyhow::Error>>>::from_residual\(.*)$", "", fn, flags=re.M)


def parser(mir):
    obj = successes(body(mir, "object_file"))
    check("debug storage => _2;" in obj and "debug name => _3;" in obj, "parser native lookup")
    uses(obj, [0, 23, 149, 150, 161, 162, 163],
         r"_23 = Option::<ObjectFile<'_>>::None",
         r"_0 = Result::<Option<ObjectFile<'_>>, anyhow::Error>::Ok\(move _23\)",
         r"_162 = <Origin as Default>::default\(\)",
         r"_163 = bald_input_storage::native_names::<impl LinkStorage>::has_native_name\(copy _2, copy _3\)",
         r"_161 = Origin::with_native\(move _162, move _163\)",
         r"_150 = ObjectFile::<'_> \{ name: copy _3, .* origin: move _161, .* \}",
         r"_149 = Option::<ObjectFile<'_>>::Some\(move _150\)",
         r"_0 = Result::<Option<ObjectFile<'_>>, anyhow::Error>::Ok\(move _149\)")
    # Source coordinates can move. Match only the exact closure type in
    # this crate and verify every argument of the boxing map.
    closure = r"\{closure@crates/bald-input-parse/src/lib.rs:\d+:\d+: \d+:\d+\}"
    normalized = re.sub(closure, "{closure}", mir)
    graph(normalized, "object_parse_impl",
          "_1: &Par, _2: &LinkStorage, _3: &str, _4: &[u8], _5: ParseOptions<'_>) "
          "-> Result<Option<&mut ObjectFile<'_>>, anyhow::Error>", [
        call("_8 = object_file(copy _1, copy _2, copy _3, copy _4, copy _5)", 1),
        branch(7, "Option<ObjectFile<'_>>", 8, 2),
        "_9 = discriminant(_7); switchInt(move _9) -> [0: bb4, 1: bb5, otherwise: bb3];",
        "unreachable;",
        call("_11 = move ((_7 as Continue).0: std::option::Option<bald_input_types::ObjectFile<'_>>); "
             "_12 = {closure} { storage: copy _2 }; "
             "_6 = Option::<ObjectFile<'_>>::map::<&mut ObjectFile<'_>, {closure}>(copy _11, move _12)", 6),
        residual(10, 7, "Option<&mut ObjectFile<'_>>", 7),
        "_0 = Result::<Option<&mut ObjectFile<'_>>, anyhow::Error>::Ok(move _6); goto -> bb7;",
        "return;",
    ])
    graph(normalized, "object_parse_impl::{closure#0}", "_1: {closure}, _2: ObjectFile<'_>) -> &mut ObjectFile<'_>", [
        call("_3 = no_retag copy (_1.0: &bald_input_storage::LinkStorage); "
             "_0 = LinkStorage::boxed_no_drop::<'_, ObjectFile<'_>>(copy _3, copy _2)", 1),
        "return;",
    ])
    # The bitcode exit bypasses object_file. For normal inputs the recorder
    # and key go to ParseOptions unchanged, with the LTO probe enabled.
    parse_args = "_1: &Par, _2: &LinkStorage, _3: CacheRecorder<'_>, _4: &str, _5: &[u8], _6: Option<Key<'_>>"
    graph(normalized, "parse_object_or_lto", parse_args + ") -> Result<Option<&mut ObjectFile<'_>>, anyhow::Error>", [
        call("_7 = is_bitcode(copy _5)", 1),
        "switchInt(move _7) -> [0: bb3, otherwise: bb2];",
        "_8 = Option::<&mut ObjectFile<'_>>::None; "
        "_0 = Result::<Option<&mut ObjectFile<'_>>, anyhow::Error>::Ok(move _8); goto -> bb6;",
        call("_10 = LinkStorage::lld_input_validation(copy _2)", 4),
        call("_11 = LtoPolicy::Probe; _12 = Option::<&[GsymMeta]>::None; "
             "_9 = ParseOptions::<'_> { lld: move _10, cache: copy _3, lto: move _11, cache_key: copy _6, "
             "prehashed_globals: move _12 }; _13 = object_parse_impl(copy _1, copy _2, copy _4, copy _5, copy _9)", 5),
        call("_15 = &_4; _14 = {closure} { name: move _15 }; "
             "_0 = Result::<Option<&mut ObjectFile<'_>>, anyhow::Error>::map_err::<anyhow::Error, {closure}>"
             "(move _13, move _14)", 6),
        "return;",
    ])
    return """
def objectFile {α : Type} (result : Option α) (native : Bool) :=
  result.map fun x => (x, withNative initial native)
"""


def graph(mir, name, signature, expected):
    """Match complete normal blocks in order, including the return and all edges."""
    fn = body(mir, name)
    check(f"fn {name}({signature} {{" in mir, f"{name} signature")
    actual = blocks(fn)
    check(list(actual) == list(range(len(expected))) and fn.count(": {\n") == len(expected),
          f"{name} block count")
    for i, code in enumerate(expected):
        check(actual[i] == code, f"{name} bb{i}: {actual[i]}")
    return fn


def call(code, target):
    return f"{code} -> [return: bb{target}, unwind continue];"


def branch(out, ty, arg, target):
    return call(f"_{out} = <Result<{ty}, anyhow::Error> as Try>::branch(move _{arg})", target)


def residual(var, src, ty, target):
    return call(f"_{var} = move ((_{src} as Break).0: std::result::Result<!, anyhow::Error>); "
                f"_0 = <Result<{ty}, anyhow::Error> as FromResidual<Result<!, anyhow::Error>>>::from_residual(copy _{var})",
                target)


def callers(mir):
    # Check every block including the None and error paths. The joined
    # RawInput can only contain Object after writing field 7 of the Some payload.
    uses(body(mir, "lto_unit_at"), [0], r"_0 = RawInput::<'_>::Lto\(move _9\)")
    args = "_1: &Par, _2: &LinkStorage, _3: CacheRecorder<'_>, _4: &str, _5: &[u8], _6: Option<Key<'_>>, _7: (u32, u32)"
    result = ") -> Result<RawInput<'_>, anyhow::Error>"
    unit = graph(mir, "eager_unit_at", args + ", _8: Option<HeaderOffset>" + result, [
        call("_9 = copy (_7.0: u32); _10 = copy (_7.1: u32); "
             "_13 = parse_object_or_lto(copy _1, copy _2, copy _3, copy _4, copy _5, copy _6)", 1),
        branch(12, "Option<&mut ObjectFile<'_>>", 13, 2),
        "_14 = discriminant(_12); switchInt(move _14) -> [0: bb4, 1: bb5, otherwise: bb3];",
        "unreachable;",
        "_16 = move ((_12 as Continue).0: std::option::Option<&mut bald_input_types::ObjectFile<'_>>); "
        "_17 = discriminant(_16); switchInt(move _17) -> [0: bb6, 1: bb7, otherwise: bb3];",
        residual(15, 12, "RawInput<'_>", 15),
        call("_24 = scan_member_retained(copy _1, copy _2, copy _4, copy _5)", 10),
        call("_18 = copy ((_16 as Some).0: &mut bald_input_types::ObjectFile<'_>); "
             "_21 = copy ((*_18).7: bald_input_origin::Origin); "
             "_20 = bald_input_origin::Origin::with_archive_name_len(move _21, copy _9)", 8),
        call("_19 = bald_input_origin::Origin::with_rank(move _20, copy _10)", 9),
        "((*_18).7: bald_input_origin::Origin) = move _19; _22 = &(*_18); "
        "_11 = RawInput::<'_>::Object(move _22); goto -> bb14;",
        branch(23, "MemberScan<'_>", 24, 11),
        "_25 = discriminant(_23); switchInt(move _25) -> [0: bb12, 1: bb13, otherwise: bb3];",
        call("_27 = copy ((_23 as Continue).0: bald_input_scan::MemberScan<'_>); _28 = (copy _9, copy _10); "
             "_11 = lto_unit_at::<false>(copy _2, copy _4, copy _5, copy _27, move _28, copy _8)", 14),
        residual(26, 23, "RawInput<'_>", 15),
        "_0 = Result::<RawInput<'_>, anyhow::Error>::Ok(move _11); goto -> bb15;",
        "return;",
    ])
    check("debug archive_name_len => _9;" in unit and "debug rank => _10;" in unit, "eager inputs")
    for var, ty in [(9, "u32"), (10, "u32"), (18, "&mut bald_input_types::ObjectFile<'_>"),
                    (19, "bald_input_origin::Origin"), (20, "bald_input_origin::Origin"),
                    (21, "bald_input_origin::Origin"), (22, "&bald_input_types::ObjectFile<'_>")]:
        check(unit.count(f"_{var}: {ty};") == 1, f"eager local _{var}")
    graph(mir, "eager_unit", args + result, [
        call("_8 = copy (_7.0: u32); _9 = copy (_7.1: u32); _10 = (copy _8, copy _9); "
             "_11 = Option::<HeaderOffset>::None; "
             "_0 = eager_unit_at(copy _1, copy _2, copy _3, copy _4, copy _5, copy _6, move _10, move _11)", 1),
        "return;",
    ])
    direct = graph(mir, "expand_object",
                   "_1: &Par, _2: &InputContext<'_>, _3: &str, _4: &[u8], _5: InputTime, _6: u32, _7: bool) "
                   "-> Result<RawGroup<'_>, anyhow::Error>", [
        call("_8 = InputContext::<'_>::cache_recorder(copy _2)", 1),
        "switchInt(copy _7) -> [0: bb3, otherwise: bb2];",
        call("_10 = CacheRecorder::<'_>::is_enabled(copy _8)", 4),
        "_10 = const false; goto -> bb4;",
        call("_12 = copy ((_5.0: bald_input_name::NoteTime).0: u64); "
             "_13 = copy ((_5.0: bald_input_name::NoteTime).1: u32); _14 = copy (_5.1: bool); "
             "_11 = Key::<'_> { racy: move _14, path: copy _3, mtime_ns: move _12, stamp: move _13 }; "
             "_9 = core::bool::<impl bool>::then_some::<Key<'_>>(move _10, move _11)", 5),
        call("_17 = InputContext::<'_>::storage(copy _2)", 6),
        call("_18 = (const 0_u32, copy _6); "
             "_16 = eager_unit(copy _1, copy _17, copy _8, copy _3, copy _4, copy _9, move _18)", 7),
        branch(15, "RawInput<'_>", 16, 8),
        "_19 = discriminant(_15); switchInt(move _19) -> [0: bb10, 1: bb11, otherwise: bb9];",
        "unreachable;",
        "_21 = move ((_15 as Continue).0: bald_input_types::RawInput<'_>); _24 = PtrMetadata(copy _4); "
        "_23 = move _24 as u64 (IntToInt); _22 = RawGroup::<'_>::One(copy _21, move _23); "
        "_0 = Result::<RawGroup<'_>, anyhow::Error>::Ok(move _22); goto -> bb12;",
        residual(20, 15, "RawGroup<'_>", 12),
        "return;",
    ])
    check("debug rank => _6;" in direct, "direct rank argument")
    for var, ty in [(8, "bald_input_cache_state::CacheRecorder<'_>"),
                    (9, "std::option::Option<bald_input_cache_format::Key<'_>>"), (10, "bool"),
                    (17, "&bald_input_storage::LinkStorage"), (18, "(u32, u32)"), (23, "u64"), (24, "usize")]:
        check(direct.count(f"_{var}: {ty};") == 1, f"direct local _{var}")
    return """
def eager {α : Type} (result : Option α) (native : Bool) (bytes rank : Word) : Option (α × Origin) := do
  let o ← objectFile result native
  let tag ← withArchive o.2 bytes
  return (o.1, withRank tag rank)

def direct {α : Type} (result : Option α) (native : Bool) (rank : Word) :=
  eager result native 0 rank

-- The supplied key contains path, mtime_ns, stamp and racy. Only the
-- result of the recorder query is needed by the projection.
def expandObject {α κ : Type} (parse : Option κ → Option α) (native : Bool)
    (rank : Word) (key : κ) (cacheable enabled bitcode : Bool) :=
  let selected := if cacheable && enabled then some key else none
  direct (if bitcode then none else parse selected) native rank

def archiveMember {α : Type} (result : Option α) (native : Bool) (path : String) (rank : Word) :=
  if path.utf8ByteSize < 2^32 then
    eager result native (BitVec.ofNat 32 path.utf8ByteSize) rank
  else none
end ParseOrigin
"""


def archive(mir):
    # At the eager call site only. No assumption about which members get here.
    expand = body(mir, "expand")
    check("debug path => _3;" in expand and "debug rank => _13;" in expand, "archive inputs")
    uses(expand, [13, 41, 42, 43, 44, 45, 48, 52, 53],
         r"_13 = copy \(_7\.0: u32\)",
         r"_45 = core::str::<impl str>::len\(copy _3\)",
         r"_44 = <u32 as TryFrom<usize>>::try_from\(move _45\)",
         r"_43 = Result::<u32, TryFromIntError>::map_err::<.*>\(move _44, const ZeroSized: .*\)",
         r"_42 = <Result<u32, anyhow::Error> as Try>::branch\(move _43\)",
         r"_46 = discriminant\(_42\)", r"_47 = move \(\(_42 as Break\)\.0: .*\)",
         r"_48 = copy \(\(_42 as Continue\)\.0: u32\)", r"_41 = copy _48", r"_52 = &_41", r"_53 = &_13",
         r"_50 = \{closure@.*\} \{ storage: copy _17, grouped: move _51, archive_name_len: move _52, rank: move _53, .*")
    construct = body(mir, "expand::{closure#3}")
    check("debug archive_name_len => (*((*_1).2: &u32));" in construct and
          "debug rank => (*((*_1).3: &u32));" in construct, "captured archive tag")
    # Turning off debug assertions removes two temporaries and two blocks
    # before this call. Accept only the two complete pinned layouts. Do not
    # renumber the captured fields, arguments, or other locals in the body.
    delta = archive_delta(construct)
    recorder, key, pair, length, rank, offset = range(104 - delta, 110 - delta)
    storage, path, data, length_ref, rank_ref = range(208 - delta, 213 - delta)
    for local, ty in zip((key, pair, length, rank, offset, storage, path, data, length_ref, rank_ref), (
            "std::option::Option<bald_input_cache_format::Key<'_>>", "(u32, u32)", "u32", "u32",
            "std::option::Option<bald_input_archive::HeaderOffset>", "&bald_input_storage::LinkStorage",
            "&str", "&[u8]", "&u32", "&u32"), strict=True):
        check(construct.count(f"let mut _{local}: {ty};") == 1, f"archive local _{local}")
    check(construct.count(f"let _{recorder}: bald_input_cache_state::CacheRecorder<'_>;") == 1, "archive recorder")
    steps = [
        f"_{storage} = no_retag copy ((*_1).0: &bald_input_storage::LinkStorage)",
        f"_{path} = no_retag copy (_3.0: &str)",
        f"_{data} = no_retag copy (_3.1: &[u8])",
        f"_{key} = Option::<Key<'_>>::None",
        f"_{length_ref} = no_retag copy ((*_1).2: &u32)",
        f"_{length} = copy (*_{length_ref})",
        f"_{rank_ref} = no_retag copy ((*_1).3: &u32)",
        f"_{rank} = copy (*_{rank_ref})",
        f"_{pair} = (move _{length}, move _{rank})",
        f"_{offset} = Option::<HeaderOffset>::Some(copy _4)",
        f"_0 = eager_unit_at(copy _2, copy _{storage}, copy _{recorder}, copy _{path}, copy _{data}, "
        f"move _{key}, move _{pair}, move _{offset})",
    ]
    exact(blocks(construct).get(75 - delta, ""), call("; ".join(steps), 106 - delta))
    uses(construct, [storage, path, data, key, length_ref, length, rank_ref, rank, pair, offset],
         *map(re.escape, steps))


def archive_delta(construct):
    sites = [i for i, code in blocks(construct).items() if "eager_unit_at(" in code]
    check(sites in ([75], [73]), f"unknown eager archive call sites: {sites}")
    return 75 - sites[0]


def translate(origin, parse, units):
    archive(units)
    return operations(origin) + parser(parse) + callers(units)


def control(fn, mir, before, after):
    check(mir.count(before) == 1, f"stale control: {before}")
    try:
        fn(mir.replace(before, after))
    except ValueError:
        return
    raise ValueError(f"accepted changed MIR: {after}")


def verify(source, directory):
    (directory / "ParseOriginMir.lean").write_text(source)
    env = dict(os.environ, LEAN_PATH=str(directory))
    for name in ("ParseOriginMir", "ParseOrigin", "ParseOriginCases"):
        path = directory / f"{name}.lean"
        if name != "ParseOriginMir":
            path.write_text((ROOT / "verification" / path.name).read_text())
        run = subprocess.run(["lean", "-DwarningAsError=true", "-o", f"{name}.olean", path.name],
                             cwd=directory, env=env, text=True, stdout=subprocess.PIPE)
        print(run.stdout, end="")
        run.check_returncode()
    audits = re.findall(r"'ParseOrigin\.(\w+)' depends on axioms: \[(.*?)\]", run.stdout)
    expected = {"eager_exact", "direct_exact", "direct_origin", "member_origin", "member_length", "archive_origin"}
    check({name for name, _ in audits} == expected, "missing audit")
    for name, axioms in audits:
        check(set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, name)


def project(directory, mode=None):
    directory.mkdir()
    mir = []
    for part in ("origin", "parse", "expansion-units"):
        path = directory / f"{part}.mir"
        emit_mir(f"bald-input-{part}", path)
        mir.append(path.read_text())
    origin, parse, units = mir
    source = translate(origin, parse, units)
    delta = archive_delta(body(units, "expand::{closure#3}"))
    if mode is not None:
        check(delta == (0 if mode else 2), "archive MIR does not match requested debug assertions")
    control(parser, parse, "origin: move _161", "origin: move _162")
    control(parser, parse, "cache_key: copy _6, prehashed_globals: move _12",
            "cache_key: copy _8, prehashed_globals: move _12")
    control(callers, units, "let mut _21: bald_input_origin::Origin;", "let mut _21: u32;")
    control(callers, units, "with_rank(move _20, copy _10)", "with_rank(move _20, copy _9)")
    control(callers, units, "Origin) = move _19;", "Origin) = move _20;")
    control(callers, units, "with_archive_name_len(move _21, copy _9)", "with_archive_name_len(move _21, copy _10)")
    control(callers, units, "_18 = (const 0_u32, copy _6)", "_18 = (copy _6, const 0_u32)")
    control(callers, units, "RawGroup::<'_>::One(copy _21, move _23)", "RawGroup::<'_>::One(copy _21, const 0_u64)")
    control(callers, units, "then_some::<Key<'_>>(move _10, move _11)", "then_some::<Key<'_>>(copy _7, move _11)")
    control(callers, units, "_17 = discriminant(_16);\n        switchInt(move _17) -> [0: bb6, 1: bb7",
            "_17 = discriminant(_16);\n        switchInt(move _17) -> [0: bb7, 1: bb6")
    pair = 106 - delta
    control(archive, units, f"_{pair} = (move _{pair+1}, move _{pair+2})",
            f"_{pair} = (move _{pair+2}, move _{pair+1})")
    control(archive, units, f"_{211-delta} = no_retag copy ((*_1).2: &u32)",
            f"_{211-delta} = no_retag copy ((*_1).2: &i32)")
    verify(source, directory)
    return source


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--both", action="store_true", help="emit fresh dev MIR with overflow and debug checks on and off")
    cli.add_argument("--keep", type=Path, help="retain MIR and compiled projections in a new directory")
    args = cli.parse_args()
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        root = args.keep.resolve() if args.keep else Path(tmp)
        if args.keep:
            root.mkdir()
        if not args.both:
            project(root / "dev")
            return
        # BALD_MIR_DIR may contain a single profile. Never reuse it for a
        # two-mode check. Give rustc distinct output paths in both modes.
        os.environ.pop("BALD_MIR_DIR", None)
        sources = []
        for mode in (True, False):
            os.environ["CARGO_PROFILE_DEV_DEBUG_ASSERTIONS"] = str(mode).lower()
            os.environ["CARGO_PROFILE_DEV_OVERFLOW_CHECKS"] = str(mode).lower()
            sources.append(project(root / ("checked" if mode else "unchecked"), mode))
        check(sources[0] == sources[1], "origin projections disagree between modes")


if __name__ == "__main__":
    main()
