"""Project both payload walks from the selected zlib-rs Inflate implementation."""
from pathlib import Path
import re
from textwrap import dedent, indent

from adler_vector_source import merge
import inflate_bits_source as bits
import inflate_check
import inflate_header_source as header
import inflate_match_source as match
import inflate_tables_source as tables
from section_source import once
from shard_release import section

CASE = Path(__file__).with_name("inflate_payload")


def validate(src):
    match.writer.validate(src)
    bits.validate(src)
    tables.validate(src)
    # release.inputs checks the only differences in guest inflate.rs,
    # the target feature attributes. The copied Rust body is pinned below.


def additions():
    return {
        "inflate/window.rs": (CASE / "window.rs").read_text(),
        "lib.rs": "pub use self::inflate::payload;\n",
        "inflate.rs": (CASE / "shared.rs").read_text() + "\n" + (CASE / "observe.rs").read_text(),
    }


def fill(name, **params):
    data = (CASE / (name + ".rt.in")).read_text()
    for key, body in params.items():
        data = once(data, "    // " + key.upper(), indent(body, "    "))
    return data


def lookup(slow):
    # Both lookups are the same two loops. Specialize the subtable index
    # to base=skip=0 for a root. A failed pull returns with no drops.
    length = section(slow, "                        // get a literal,", "\n                        self.length =")
    distance = section(slow, "                        // get distance code", "\n                        if here.op & 64")
    for mode in (length, distance):
        if (mode.count("if let Err(return_code) = bit_reader.pull_byte()") != 2
                or mode.count("bit_reader.drop_bits(") != 2
                or mode.count("self.back +=") != 2):
            raise ValueError("review short reads and drop accounting")
    code = dedent(section(length, "                                let bits = bit_reader.bits((last.bits",
                          "\n                                if last.bits"))
    code = once(code, "here = len_table[(last.val + (bits >> last.bits)) as usize];",
                "entry(table, base + ((bits >> skip) as usize))")
    code = code.replace("last.bits", "skip").replace("last.op", "width").replace("bit_reader.", "r.")
    link = section(length, "here.op != 0 && here.op &", " {")
    if section(distance, "here.op & 0xf0", " {") != link.split(" && ")[1]:
        raise ValueError("mismatched link flags")
    return fill("Lookup", index=code, link=once(link, "here.op != 0", "(dist || here.op != 0)"))


def walk(fast):
    # dolen and dodist use the same drop, secondary index and extra-bit
    # arithmetic. Factor the two while keeping Rust's u16 operations.
    mask, = {line.split(" = ")[1].replace("state.len_table.bits", "width").replace("state.dist_table.bits", "width")
             for line in fast.splitlines() if "mask = " in line}
    head = f"let mask = {mask}\ntable[(hold & mask) as usize]"
    offsets = [section(line, "[(here.val +", ";") for line in fast.splitlines() if "code[(here.val +" in line]
    if len(offsets) != 2 or offsets[0] != offsets[1]:
        raise ValueError("review secondary lookups")
    sub = "let op = here.op;\ntable" + offsets[0].replace("bit_reader.", "r.")
    addition, = {line.split(" = ")[1] for line in fast.splitlines() if " = here.val + bit_reader.bits(" in line}
    if (fast.count("let op = op & MAX_BITS;") != 2 or fast.count("bit_reader.drop_bits(op);") != 2
            or fast.count("(op & 64) == 0") != 2 or fast.count("op & 16 != 0") != 2):
        raise ValueError("review fast walk")
    extended = ("let op = op & 15;\nlet v = " + addition.replace("here.val", "val").replace("bit_reader.", "r.")
                + "\nr.drop_bits(op);\n(v, op)")
    return fill("Walk", head=head, secondary=sub, extended=extended)


def unroll(fast):
    # Keep the preload from the unrefilled hold and the two nested direct
    # literal writes. Read the distance root BEFORE testing for refill.
    old = section(fast, "            let bits = bit_reader.bits_in_buffer();", "\n\n            // Safety:")
    choose = section(fast, "            if bits as usize >= state.len_table.bits", "\n        };")
    cache = dedent(old) + "\nr.refill();\n" + dedent(choose)
    cache = once(cache, "bits as usize >= state.len_table.bits", "bits >= width")
    literals = dedent(section(fast, "        if here.op == 0 {\n            writer", "\n\n        'dolen"))
    root = dedent(section(fast, "                here = dcode[(bit_reader.hold()", "\n                    debug_assert!"))
    root = once(root, "MAX_BITS + MAX_DIST_EXTRA_BITS", "15 + 13")
    root = "let " + root + "\n    r.refill();\n}\nhere"

    def index(code):
        code = code.replace("bit_reader.", "r.")
        code = code.replace("lcode[(hold & lmask) as usize]", "head(table, width, hold)")
        for key in ("l", "d"):
            code = code.replace(f"{key}code[(r.hold() & {key}mask) as usize]", "head(table, width, r.hold())")
        return code

    recorded = ("let mut writer = Vec::new();\nlet before = r.bits_in_buffer();\n"
                + index(literals) + "\n(writer, here, before - r.bits_in_buffer())")
    return fill("Fast", cached=index(cache), distance_root=index(root), literals=recorded)


def symbol(slow):
    count, = {line.split(" = ")[1][:-1] for line in slow.splitlines() if "self.extra = (here.op &" in line}
    extra, = {re.sub(r"self\.(length|offset)", "value", line.strip())
              for line in slow.splitlines() if "+= bit_reader.bits(extra)" in line}
    consumption = ("if extra != 0 {\n    if grow(r, extra).is_err() {\n        return None;\n    }\n    "
                   + extra.replace("bit_reader.", "r.") + "\n    r.drop_bits(extra as u8);\n}\nSome(value)")
    return fill("Symbol", count=once(once(count, "here.op", "op"), "MAX_BITS", "15"), extra=consumption)


def library(src):
    validate(src)
    raw = match.validate(src)
    slow = section(raw, "    fn len_and_friends(", "\n                    Mode::Match =>")
    fast = section(raw, "unsafe fn inflate_fast_help_impl<", "\n    state.bit_reader = bit_reader;")
    for literal in ("const MAX_BITS: u8 = 15;", "const MAX_DIST_EXTRA_BITS: u8 = 13;"):
        if raw.count(literal) != 1:
            raise ValueError("review bit limits")
    # The same strengthened need_bits contract works for both the
    # dynamic header and the payload. Here we allow 22 buffered bits.
    grow = (header.ASSETS / "State.rt").read_text()
    grow = grow[grow.index("#[total]"):].replace("specs.Ready", "specs.Clean")
    return "\n".join([
        bits.library(src),
        once(tables.declarations(src), "pub(crate) struct Code", "pub struct Code"),
        (CASE / "Validate.rt").read_text(), lookup(slow), walk(fast), unroll(fast),
        (CASE / "Step.rt").read_text(), grow, symbol(slow),
    ])


def proof(project):
    shared = (header.ASSETS / "Proof.antt.in").read_text()
    for path, name in (("specs/Lib", "Spec"), ("proofs/Invariants", "Invariants"), ("proofs/Lib", "Proof")):
        dest = project / (path + ".antt")
        data = merge(dest.read_text(), CASE / (name + ".antt.in"))
        if name == "Proof":
            data = once(data, "-- STREAM", section(shared, "repack :", "\n\nadvanced :"))
            grow = [section(shared, "pub grow-returns-clause-" + suffix, "\n\n") for suffix in ("state", "logical")]
            data = once(data, "-- GROW", "\n\n".join(grow))
        if name == "Spec":
            data += "\n" + section((header.ASSETS / "Spec.antt.in").read_text(), "abbrev pub amount", "\n\n") + "\n"
        dest.write_text(data)


def stage(root, src):
    writer = match.writer.CASE
    inflate_check.library(root, writer, match.indexed_writer(src))
    inflate_check.library(root, match.CASE, match.library(src), (writer.name,))
    fixture = (CASE / "shared.rs").read_text() + "\n" + (CASE / "Checked.rt").read_text()
    fixture = once(fixture, "t: &Status) {", "t: &Status)\n"
                   "    requires { r.now.ptr ≤ r.now.end × r.now.end ≡ length r.now.bytes.now }\n{")
    library_src = library(src) + "\n" + fixture + "\n" + (CASE / "Run.rt").read_text()
    target = inflate_check.library(root, bits.CASE, library_src, (writer.name, match.CASE.name))
    project = target.parent.parent
    tables.files(project, src)
    proof(project)
    build = project / "BUILD.bazel"
    code = once(build.read_text(), '"rattle_library")', '"rattle_library", "rattle_test")')
    build.write_text(code + 'rattle_test(name="check", crate=":inflate_bits", proved=True, o3=True, fallback=False)\n')
    inflate_check.client(root, "check", CASE / "client.rs", (bits.CASE.name,))
    driver = root / "check/src/main.rs"
    driver.write_text(once(driver.read_text(), "inflate_payload::", "inflate_bits::"))
