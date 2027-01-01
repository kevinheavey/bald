"""Project Table, LenLens and CodeLens from the Cargo-selected Inflate dispatcher."""
from pathlib import Path
import re
from textwrap import dedent, indent

from adler_vector_source import merge
import inflate_bits_source as bits
import inflate_check
import inflate_tables_source as tables
import inflate_trailer_source as trailer
from section_source import once
from shard_release import section

# Reuse the release stream driver and the public observation point after
# each inflate call. Only the private state recorded there is different.
CASE = trailer.CASE
ASSETS = Path(__file__).with_name("inflate_headers")


def validate(src):
    trailer.validate(src)
    tables.validate(src)


def additions():
    return {"inflate.rs": (ASSETS / "observe.rs").read_text(), "stable.rs": trailer.additions()["stable.rs"]}


def bad(code, count):
    changed, n = re.subn(r"mode = Mode::Bad;\n +break 'label self\.bad", "return Step::Bad", code)
    if n != count:
        raise ValueError("changed error exits")
    return changed


def reading(template, code, params, rejects):
    # Short input retains this phase and all held bits. grow is a
    # contract-strengthening wrapper around the projected need_bits.
    code = bad(dedent(code), rejects)
    for n in params:
        call = f"need_bits!(self, {n});"
        spaces = code[:code.index(call)].split("\n")[-1]
        code = once(code, call,
                    f"if grow(&mut self.bit_reader, {n}).is_err() {{\n{spaces}    return Step::Short;\n{spaces}}}")
    return once((ASSETS / (template + ".rt.in")).read_text(), "        // BODY", indent(code, "        "))


def lookup(mode):
    code = dedent(section(mode, "                            let here = loop {", "\n\n                            let here_bits"))
    # Mode::CodeLens always indexes the metadata table. peek keeps the
    # exact low-bit lookup and exposes its bounds to the loop.
    old = section(code, "    let bits =", "\n    if here.bits <=")
    peek = once(old, "self.bit_reader.bits(self.len_table.bits)", "r.bits(width)")
    peek = once(peek, "let here = self.len_table_get(bits as usize);", "table[bits as usize]")
    code = once(code, old, "    let here = peek(r, table, width);")
    code = once(code, "self.bit_reader.bits_in_buffer()", "r.bits_in_buffer()")
    code = once(code, "pull_byte!(self);", "if r.pull_byte().is_err() {\n        return None;\n    }")
    template = once((ASSETS / "Lookup.rt.in").read_text(), "    // PEEK", peek)
    return once(template, "    // LOOKUP", indent(code, "    "))


def inspector(headers):
    out = (ASSETS / "Inspect.rt.in").read_text()
    for kind, source, field, pad in (("Codes", "codes", "meta", 8), ("Lens", "len", "lit", 4),
                                     ("Dists", "dist", "dist", 4)):
        pos = headers.index("CodeType::" + kind + ",")
        start = headers.rindex("                        let InflateTable::Success", 0, pos)
        end = headers.index("\n                        };", pos)
        code = bad(dedent(headers[start:end] + "\n                        };"), 1)
        code = once(code, "&mut self.work", "&mut t.work")
        code = once(code, f"&mut self.{source}_codes", f"&mut t.{field}")
        code = code.replace("self.", "h.")
        out = once(out, " " * pad + "// " + kind, indent(code, " " * pad))
    return out


def library(src):
    validate(src)
    raw = (src / "inflate.rs").read_text()
    headers = section(raw, "                    Mode::Table => {", "\n                    Mode::Dict => {")
    shape = section(headers, "                        need_bits!(self, 14);", "\n\n                        break 'blk Mode::LenLens;")
    alphabet = section(headers, "                        // permutation", "\n\n                        let InflateTable::Success")
    codes = headers[headers.index("                    Mode::CodeLens => {"):]
    consume = section(codes, "                            let here_bits = here.bits;",
                      "\n                        }\n\n                        // check for end-of-block")
    eob = section(codes, "                        if self.lens[256] == 0 {", "\n\n                        // build code tables")
    loop = once((ASSETS / "Loop.rt.in").read_text(), "        // END", indent(bad(dedent(eob), 1), "        "))
    counts = [f"usize::from(here_bits) + {n}" for n in (2, 3, 7)]
    return "\n".join([
        bits.library(src),
        once(tables.declarations(src), "pub(crate) struct Code", "pub struct Code"),
        (ASSETS / "State.rt").read_text(),
        reading("Consume", consume, counts, 4),
        lookup(codes), loop,
        reading("Shape", shape, ["14"], 1),
        reading("Alphabet", alphabet, ["3"], 0),
        (ASSETS / "Validate.rt").read_text(),
        inspector(headers),
    ])


def stage(root, src):
    target = inflate_check.library(root, bits.CASE, library(src))
    project = target.parent.parent
    tables.files(project, src)
    for path, name in (("specs/Lib", "Spec"), ("proofs/Invariants", "Invariants"), ("proofs/Lib", "Proof")):
        dest = project / (path + ".antt")
        dest.write_text(merge(dest.read_text(), ASSETS / (name + ".antt.in")))
    build = project / "BUILD.bazel"
    code = once(build.read_text(), '"rattle_library")', '"rattle_library", "rattle_test")')
    build.write_text(code + 'rattle_test(name="check", crate=":inflate_bits", proved=True, o3=True, fallback=False)\n')
    inflate_check.client(root, "check", ASSETS / "client.rs", (bits.CASE.name,))
