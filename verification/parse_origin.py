"""Run with python3 verification/parse_origin.py and the pinned Lean on PATH.

Read the origin slice of development MIR. Reject changes to the recognized
control flow and operands. Emit the word operations into a temporary module.
The allocator, Option.map, Result.map_err and Try have their usual Rust
semantics. Everything before object construction can refuse or divert to IR.
"""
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
    uses(successes(body(mir, "object_parse_impl")), [0, 6, 7, 8, 11, 12],
         r"_8 = object_file\(copy _1, copy _2, copy _3, copy _4, copy _5\)",
         r"_7 = <Result<Option<ObjectFile<'_>>, anyhow::Error> as Try>::branch\(move _8\)",
         r"_9 = discriminant\(_7\)",
         r"_10 = move \(\(_7 as Break\)\.0: .*\)",
         r"_11 = move \(\(_7 as Continue\)\.0: .*\)",
         r"_12 = \{closure@.*\} \{ storage: copy _2 \}",
         r"_6 = Option::<ObjectFile<'_>>::map::<&mut ObjectFile<'_>, \{closure@.*\}>\(copy _11, move _12\)",
         r"_0 = Result::<Option<&mut ObjectFile<'_>>, anyhow::Error>::Ok\(move _6\)")
    uses(body(mir, "object_parse_impl::{closure#0}"), [0, 2],
         r"_0 = LinkStorage::boxed_no_drop::<'_, ObjectFile<'_>>\(copy _3, copy _2\)")
    uses(body(mir, "parse_object_or_lto"), [0, 8, 13],
         r"_8 = Option::<&mut ObjectFile<'_>>::None",
         r"_0 = Result::<Option<&mut ObjectFile<'_>>, anyhow::Error>::Ok\(move _8\)",
         r"_13 = object_parse_impl\(copy _1, copy _2, copy _4, copy _5, copy _9\)",
         r"_0 = Result::<Option<&mut ObjectFile<'_>>, anyhow::Error>::map_err::<.*>\(move _13, move _14\)")
    return """
def objectFile {α : Type} (result : Option α) (native : Bool) :=
  result.map fun x => (x, withNative initial native)
"""


def callers(mir):
    # Check both writes of the joined RawInput local, including the other
    # arm's constructor. Only Object projects to a stage-79 parsed value.
    uses(body(mir, "lto_unit_at"), [0], r"_0 = RawInput::<'_>::Lto\(move _9\)")
    unit = body(mir, "eager_unit_at")
    exact(blocks(unit)[9], "((*_18).7: bald_input_origin::Origin) = move _19; _22 = &(*_18); "
          "_11 = RawInput::<'_>::Object(move _22); goto -> bb14;")
    check("debug archive_name_len => _9;" in unit and "debug rank => _10;" in unit, "eager inputs")
    uses(successes(unit), [0, *range(7, 14), 16, *range(18, 23)],
         r"_9 = copy \(_7\.0: u32\)", r"_10 = copy \(_7\.1: u32\)",
         r"_13 = parse_object_or_lto\(copy _1, copy _2, copy _3, copy _4, copy _5, copy _6\)",
         r"_12 = <Result<Option<&mut ObjectFile<'_>>, anyhow::Error> as Try>::branch\(move _13\)",
         r"_14 = discriminant\(_12\)", r"_15 = move \(\(_12 as Break\)\.0: .*\)",
         r"_16 = move \(\(_12 as Continue\)\.0: .*\)", r"_17 = discriminant\(_16\)",
         r"_18 = copy \(\(_16 as Some\)\.0: &mut bald_input_types::ObjectFile<'_>\)",
         r"_21 = copy \(\(\*_18\)\.7: bald_input_origin::Origin\)",
         r"_20 = bald_input_origin::Origin::with_archive_name_len\(move _21, copy _9\)",
         r"_19 = bald_input_origin::Origin::with_rank\(move _20, copy _10\)",
         r"\(\(\*_18\)\.7: bald_input_origin::Origin\) = move _19",
         r"_22 = &\(\*_18\)", r"_11 = RawInput::<'_>::Object\(move _22\)",
         r"_28 = \(copy _9, copy _10\)",
         r"_11 = lto_unit_at::<false>\(copy _2, copy _4, copy _5, copy _27, move _28, copy _8\)",
         r"_0 = Result::<RawInput<'_>, anyhow::Error>::Ok\(move _11\)")
    uses(body(mir, "eager_unit"), [0, 7, 8, 9, 10, 11],
         r"_8 = copy \(_7\.0: u32\)", r"_9 = copy \(_7\.1: u32\)", r"_10 = \(copy _8, copy _9\)",
         r"_11 = Option::<HeaderOffset>::None",
         r"_0 = eager_unit_at\(copy _1, copy _2, copy _3, copy _4, copy _5, copy _6, move _10, move _11\)")
    direct = body(mir, "expand_object")
    check("debug rank => _6;" in direct, "direct rank argument")
    uses(successes(direct), [0, 6, 15, 16, 18, 21, 22],
         r"_18 = \(const 0_u32, copy _6\)",
         r"_16 = eager_unit\(copy _1, copy _17, copy _8, copy _3, copy _4, copy _9, move _18\)",
         r"_15 = <Result<RawInput<'_>, anyhow::Error> as Try>::branch\(move _16\)",
         r"_19 = discriminant\(_15\)", r"_20 = move \(\(_15 as Break\)\.0: .*\)",
         r"_21 = move \(\(_15 as Continue\)\.0: .*\)",
         r"_22 = RawGroup::<'_>::One\(copy _21, move _23\)",
         r"_0 = Result::<RawGroup<'_>, anyhow::Error>::Ok\(move _22\)")
    return """
def eager {α : Type} (result : Option α) (native : Bool) (bytes rank : Word) : Option (α × Origin) := do
  let o ← objectFile result native
  let tag ← withArchive o.2 bytes
  return (o.1, withRank tag rank)

def direct {α : Type} (result : Option α) (native : Bool) (rank : Word) :=
  eager result native 0 rank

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
    uses(construct, [106, 107, 108, 109, 211, 212],
         r"_211 = no_retag copy \(\(\*_1\)\.2: &u32\)", r"_107 = copy \(\*_211\)",
         r"_212 = no_retag copy \(\(\*_1\)\.3: &u32\)", r"_108 = copy \(\*_212\)",
         r"_106 = \(move _107, move _108\)", r"_109 = Option::<HeaderOffset>::Some\(copy _4\)",
         r"_0 = eager_unit_at\(copy _2, copy _208, copy _104, copy _209, copy _210, move _105, move _106, move _109\)")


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


def main():
    subprocess.run([ROOT / "scripts/check-lean-version.sh"], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        mir = []
        for part in ("origin", "parse", "expansion-units"):
            path = directory / f"{part}.mir"
            emit_mir(f"bald-input-{part}", path)
            mir.append(path.read_text())
        origin, parse, units = mir
        source = translate(origin, parse, units)
        control(parser, parse, "origin: move _161", "origin: move _162")
        control(callers, units, "with_rank(move _20, copy _10)", "with_rank(move _20, copy _9)")
        control(callers, units, "Origin) = move _19;", "Origin) = move _20;")
        control(archive, units, "_106 = (move _107, move _108)", "_106 = (move _108, move _107)")
        verify(source, directory)


if __name__ == "__main__":
    main()
