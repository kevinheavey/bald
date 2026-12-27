"""Check the normal paths in DriverPcMetadataStorage against freshly emitted MIR.

Specialize set_aside to GNU without a script. Project the loop up to
the first nonzero hit, SFrame up to a lookup hit, and both passes of
mark_metadata_storage up to the first script plan. The dropped paths
are unreachable by the proofs in DriverPcMetadataStorage. Trust the
standard iterator, Vec, indexing, Option, hash lookup and slice contracts
and normal returns. Fingerprints include types, closures and erased blocks.
"""

import hashlib
from pathlib import Path
import re

from proof_mir import check


# Identical in the two modes. Review the paths before updating these.
BODIES = {
    "script-linker-made": ("LINKER_MADE", "b4bedc48cb4c9f37ad74919e4503a06c43c8ab76d53933074fea7965cba1ef21"),
    "layout-bin-hosted": ("set_aside", "38f1c879b9d3716cbbb87177c8a22758b3731bbe5aa17f1080856dcac482b3ba"),
    "layout-bin-sframe": ("merge", "50b2cae05d1f227f618f1d8b47377fc77f641396758ae99487f5088f673852a7"),
    "layout-bin-names": ("mark_metadata_storage", "6905951c9e0aded62fea739dfea5003f561f8a741ef85db436d38115dbbb735d"),
}


def blocks(body):
    pairs = re.findall(r"^    bb(\d+): \{\n(.*?)^    }", body, re.M | re.S)
    code = {int(i): " ".join(b.split()) for i, b in pairs}
    check(len(code) == len(pairs), "duplicate block")
    return code


def call(code, i, *operands, successor=None):
    target = i + 1 if successor is None else successor
    check(all(x in code[i] for x in operands) and f" -> [return: bb{target}," in code[i],
          f"unexpected call in bb{i}: {code[i]}")


def catalog(f):
    # Resolve the array through its promotion, then recover the name
    # operand of each tuple in array order. Its flags are never read.
    decl, array = f
    check("_164 = const LINKER_MADE::promoted[0]; _2 = &(*_164); _1 = &(*_2); _0 = move _1 as" in decl[0],
          "LINKER_MADE promotion")
    code = array[0]
    slots, = re.findall(r"_1 = \[(.*?)\]; _0 = &_1; return;", code)
    entries = {}
    for m in re.finditer(
        r'(_\d+) = const b"([.A-Za-z0-9_-]{1,32})"; (_\d+) = &\(\*\1\); '
        r'(_\d+) = move \3 as &\[u8\] \(PointerCoercion\(Unsize, Implicit\)\); '
        r'(?:_\d+ = BitOr\([^;]+\); )?(_\d+) = \(move \4, [^)]+\);', code
    ):
        entries["move " + m[5]] = m[2]
    check(len(entries) == len(slots.split(", ")) == 37, "LINKER_MADE entries")
    return [entries[s] for s in slots.split(", ")]


def hosted(f):
    h, project, keep, promoted = f
    call(h, 0, "_4 = Vec::<HostedInputs>::new()")
    call(h, 1, "_10 = const bald_script_linker_made::LINKER_MADE;", "_9 = ", ">::iter(move _10)")
    call(h, 2, "_8 = ", "Iterator>::map::<&[u8]", "(move _9, const ZeroSized:")
    check(project[0] == "_0 = copy ((*_2).0: &[u8]); return;", "name projection")
    check(h[3] == "switchInt(copy _2) -> [0: bb5, otherwise: bb4];" and h[4] == "_12 = Not(copy _3); goto -> bb6;",
          "gnu && !scripted")
    call(h, 6, "_13 = ", ">::as_slice(move _14)")
    extra, = re.findall(r'_14 = const b"([.a-z]+)";', h[6])
    call(h, 7, "_11 = ", ">::then_some::<&[u8]>(move _12, move _13)")
    call(h, 8, "_7 = ", "Iterator>::chain::<Option<&[u8]>>(move _8, move _11)")
    call(h, 9, "_16 = &_2; _17 = &_3;", "gnu: move _16, scripted: move _17", "_6 = ",
         "Iterator>::filter::<", "(move _7, move _15)")
    check(keep[0] == "_3 = copy (*_2); _8 = no_retag copy ((*_1).0: &bool); _4 = copy (*_8); "
          "switchInt(move _4) -> [0: bb1, otherwise: bb3];", "GNU filter arm")
    call(keep, 3, "_6 = &_3; _7 = const set_aside::{closure#1}::promoted[0]; _0 = ", ">::ne(move _6, move _7)")
    check(keep[4] == "return;", "filter exit")
    omit, = re.findall(r'^_1 = const b"([.a-z]+)"; _0 = &_1; return;$', promoted[0])
    call(h, 10, "_5 = ", "IntoIterator>::into_iter(move _6)")
    check(h[11] == "_18 = move _5; goto -> bb12;", "iterator binding")
    call(h, 12, "_20 = &mut _18; _19 = ", "Iterator>::next(copy _20)")
    check(h[13] == "_21 = discriminant(_19); switchInt(move _21) -> [0: bb16, 1: bb15, otherwise: bb14];"
          and h[16] == "_0 = move _4; return;", "hosted return")
    call(h, 15, "_22 = copy ((_19 as Some).0: &[u8]); _25 = &((*_1).2:", "_24 = ",
         ">::get::<[u8]>(move _25, copy _22)", successor=17)
    check(h[17] == "_26 = discriminant(_24); switchInt(move _26) -> [1: bb18, 0: bb12, otherwise: bb14];",
          "lookup miss must continue")
    call(h, 18, "_41 = no_retag copy ((_24 as Some).0:", "_23 = copy (*_41); _28 = &mut ((*_1).1:",
         "_27 = <Vec<OutputSection> as IndexMut<OutputSectionId>>::index_mut(move _28, copy _23)")
    size, = re.findall(r"^_30 = copy \(\(\*_27\).5: u64\); _29 = Eq\(move _30, const (\d+)_u64\); "
                       r"switchInt\(move _29\) -> \[0: bb20, otherwise: bb12\];$", h[19])
    return extra, omit, size


def sframe(f):
    h = f[0]
    call(h, 0, "_11 = &((*_4).2: hashbrown::map::HashMap", "_12 = ", ">::index(move _13, const RangeFull)")
    key, = re.findall(r'_13 = const b"([.a-z]+)";', h[0])
    call(h, 1, "_10 = ", ">::get::<[u8]>(move _11, copy _12)")
    # Either relocation discriminant takes the same return on a lookup miss.
    check(h[2] == "_9 = (copy _5, move _10); _15 = discriminant((_9.0: std::option::Option<u32>)); "
          "switchInt(move _15) -> [1: bb3, 0: bb5, otherwise: bb16];", "SFrame relocation")
    check(h[3] == "_14 = discriminant((_9.1: std::option::Option<&bald_layout_merge_types::OutputSectionId>)); "
          "switchInt(move _14) -> [1: bb4, 0: bb5, otherwise: bb16];", "SFrame lookup")
    check(h[5] == "_6 = Option::<MetadataSection<Plan>>::None; _0 = Result::<Option<MetadataSection<Plan>>, "
          "anyhow::Error>::Ok(move _6); goto -> bb32;" and h[32] == "return;", "SFrame empty return")
    return key


def mark(f):
    h = f[0]
    for i in range(5):
        v = 6 + 3 * i
        call(h, 2*i, f"_{v+2} = &((*_2).{i}:", f"_{v+1} = Option::<", f">::as_ref(move _{v+2})")
        call(h, 2*i+1, f"_{v} = Option::<", ">::map::<OutputSectionId,", f"(move _{v+1}, const ZeroSized:")
        check(f[i+1][0] == "_0 = copy ((*_2).0: bald_layout_merge_types::OutputSectionId); return;",
              "metadata id")
    call(h, 10, "_5 = [move _6, move _9, move _12, move _15, move _18]; _25 = &_5; _24 = move _25 as",
         "_23 = ", ">::iter(move _24)")
    call(h, 11, "_22 = &mut _23; _21 = ", "Iterator>::any::<", "(move _22, Option::<OutputSectionId>::is_some)")
    check(h[12] == "switchInt(move _21) -> [0: bb20, otherwise: bb13];", "metadata predicate")
    # For either answer, no plans means neither loop body can run.
    call(h, 13, "_27 = ", ">::iter_mut(copy _3)")
    call(h, 14, "_26 = ", "IntoIterator>::into_iter(move _27)")
    check(h[15] == "_28 = move _26; goto -> bb16;", "policy iterator")
    call(h, 16, "_30 = &mut _28; _29 = ", "Iterator>::next(copy _30)")
    check(h[17] == "_31 = discriminant(_29); switchInt(move _31) -> [0: bb20, 1: bb19, otherwise: bb18];",
          "empty policy loop")
    call(h, 20, "_33 = <&mut [ScriptSecPlan] as IntoIterator>::into_iter(copy _3)")
    check(h[21] == "_34 = move _33; goto -> bb22;", "plan iterator")
    call(h, 22, "_36 = &mut _34; _35 = ", "Iterator>::next(copy _36)")
    check(h[23] == "_37 = discriminant(_35); switchInt(move _37) -> [0: bb25, 1: bb24, otherwise: bb18];"
          and h[25] == "return;", "empty plan loop")


def project(functions):
    names = ',\n   '.join(f'literal "{n}"' for n in catalog(functions["LINKER_MADE"]))
    extra, omit, size = hosted(functions["set_aside"])
    key = sframe(functions["merge"])
    mark(functions["mark_metadata_storage"])
    return f'''def linkerMade : List (Slice Std.U8) :=
  [{names}]

def names := (linkerMade ++ [literal "{extra}"]).filter (fun n => decide (n ≠ literal "{omit}"))

def skip (out : OutSecs) (n : Slice Std.U8) : Bool :=
  match bound out n with
  | none => true
  | some i => (out.secs.val[i.val]?).any (fun s => s.size == {size}#u64)

def setAside (out : OutSecs) : Option (List Std.U32 × OutSecs) :=
  if names.all (skip out) then some ([],out) else none

def frame := literal "{key}"

def sframe (out : OutSecs) (rows : List (Slice Placement)) :
    Option (Option Unit × OutSecs × List (Slice Placement)) :=
  if (bound out frame).isNone then some (none,out,rows) else none

def mark (plans : List Unit) (out : OutSecs) : Option OutSecs :=
  if plans.isEmpty then some out else none
'''


def verify(mode_dir: Path):
    functions = {}
    for package, (key, digest) in BODIES.items():
        text = (mode_dir / f"bald-{package}.mir").read_text()
        bodies = re.findall(r"^(?:fn |const )" + key + r".*?^}", text, re.M | re.S)
        check(hashlib.sha256("\n".join(bodies).encode()).hexdigest() == digest, f"MIR drift in {package}::{key}")
        functions[key] = [blocks(fn) for fn in bodies]
    source = Path(__file__).with_name("aeneas").joinpath("DriverPcMetadataStorage.lean").read_text()
    expected, = re.findall(r"-- Begin MIR projection\n(.*?)-- End MIR projection", source, re.S)
    check(project(functions) == expected, "stale storage projection")
    # Test operand and successor changes after the fingerprints.
    for key, fn, i, old, new in [
        ("LINKER_MADE", 1, 0, 'b".got"', 'b".data"'),
        ("set_aside", 0, 6, 'b".bss"', 'b".text"'),
        ("set_aside", 0, 17, "0: bb12", "0: bb18"),
        ("set_aside", 0, 19, "const 0_u64", "const 2_u64"),
        ("merge", 0, 0, 'b".sframe"', 'b".text"'),
        ("merge", 0, 3, "0: bb5", "0: bb4"),
        ("mark_metadata_storage", 0, 23, "0: bb25", "0: bb24"),
    ]:
        changed = list(functions[key])
        original = changed[fn][i]
        check(original.count(old) == 1, old)
        changed[fn] = changed[fn] | {i: original.replace(old, new)}
        try:
            matches = project(functions | {key: changed}) == expected
        except ValueError:
            matches = False
        check(not matches, f"accepted mutation {key} {old}")
    print(f"{mode_dir.name}: hosted, SFrame, metadata storage and seven rejection controls passed")
