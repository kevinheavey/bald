"""Stage Inflate's circular history and its interaction with a suspended match."""
from pathlib import Path
import re
import shutil

import adler_assembly
import adler_vector_source as vector
import inflate_match_source as match
import inflate_writer_source as writer
from section_source import checked, once
from shard_release import section

CASE = Path(__file__).with_name("inflate_window")
ADLER = "17479b18d0596299a83f38d84142b6ae868ffdeb5bec590abd9b2c3887713b2c"
WINDOW = "inflate/window.rs"


def validate(src):
    writer.validate(src)
    return (src / WINDOW).read_text(), checked(src / "adler32.rs", ADLER)


def additions():
    return {
        "lib.rs": "pub use crate::inflate::exercise;\n",
        "inflate.rs": "pub use self::window::exercise;\n",
        WINDOW: (CASE / "exercise.rs").read_text(),
    }


def fixture():
    code = once(additions()[WINDOW], "mut area:", "area:")
    init = section(code, "    let mut window =", "    for &(op,")
    code = once(code, init, "    let mut window = Window { buf: area, size, have, next };\n")
    raw = section(code, "            assert!(op <= 2);", "        }\n        answers.extend_from_slice(&checksum")
    return once(code, raw, """            assert!(op <= 1);
            window.extend(slice, op != 0, &mut checksum);
""")


def adler_body(window):
    # Specialize only the flags == 0 branches used by raw and zlib
    # streams. The raw client additionally executes gzip with its CRC.
    body = section(window, "    pub(crate) fn extend(", "    #[cfg(test)]\n    pub fn new_in")
    body = once(body, "pub(crate) fn extend", "pub fn extend")
    body = once(body, "        flags: i32,\n", "")
    body = once(body, "        crc_fold: &mut Crc32Fold,\n", "")
    body, count = re.subn(r"^ +if flags != 0 \{\n(?: +crc_fold[^\n]+\n)+ +\} else \{\n"
                          r"    ( +\*checksum[^\n]+\n)(?:    ( +\*checksum[^\n]+\n))? +\}\n",
                          r"\1\2", body, flags=re.M)
    if count != 3 or "flags" in body or "crc_fold" in body or body.count("adler32_fold_copy(") != 3:
        raise ValueError("review the window copies")
    body = once(body, "Ord::min(", "usize::min(")
    return once(body, "    ) {", "    )\n" + (CASE / "Extend.rt.in").read_text() + "    {")


def library(src):
    window, adler = validate(src)
    # The initialized Vec exposes the physical bytes, including unused
    # capacity and all the padding an overreading match operation may see.
    fields = section(window, "pub struct Window", "    pub fn into_raw_parts")
    fields = fields.replace("Window<'a>", "Window")
    fields = once(once(fields, "impl<'a>", "impl"), "WeakSliceMut<'a, u8>", "Vec<u8>")
    for name in ("buf", "size", "have", "next"):
        fields = once(fields, f"    {name}:", f"    pub {name}:")
    size = section(window, "    pub fn size(", "    pub(crate) fn set_size(")
    size = once(size, " -> usize {", """ -> usize
        ensures { result ≡ self.now.size }
    {""")
    clear = section(window, "    pub fn clear(", "    pub fn as_slice(")
    clear = once(clear, "mut self) {", """mut self)
        ensures {
            (self.new.size ≡ self.old.size) × (self.new.buf ≡ self.old.buf)
            × (self.new.have ≡ 0) × (self.new.next ≡ 0)
        }
    {""")
    fold = section(adler, "pub(crate) fn adler32_fold_copy(", "pub fn adler32_combine(")
    fold = once(fold, " -> u32 {", """ -> u32
    requires { length src.now ≤ length dst.old }
    ensures bytes { dst.new ≡ src.now ++ drop (length src.now) dst.old }
    ensures sum { result ≡ specs.digest start_checksum src.now }
{""")
    return """#![dialect(Rust)]
#![targets("x86_64-linux")]
use adler::packed::adler32_avx2_help as adler32;

#[total]
""" + fold + fields + "".join("    #[total]\n" + s for s in (size, clear, adler_body(window))) + "}\n\n" + (
        CASE / "Checked.rt").read_text() + "\n" + fixture()


def client():
    body = (match.CASE / "client.rs").read_text()
    body = once(body, "use inflate_match::{paired, Exit};", "use inflate_match::{interrupted, Exit};")
    body = once(body, "        let size = word(&mut input);",
                "        let seed = word(&mut input) as u32;\n        let size = word(&mut input);")
    return once(body, section(body, "        let (fast, slow) = paired", "    }\n    std::fs::write"),
                (CASE / "restart.rs.in").read_text())


def restart(root, src):
    # Reuse the exact verified Writer and match projection. Extend it in
    # place so that its agreement lemma is available to the resume proof.
    target = match.stage(root, src)
    target.write_text(target.read_text() + (CASE / "Resume.rt").read_text())
    path = target.parent.parent
    spec = path / "specs/Lib.antt"
    spec.write_text("pub from Rattle.inflate_window.specs use State, digest\n" + spec.read_text())
    proof = path / "proofs/Lib.antt"
    proof.write_text(vector.merge(proof.read_text(), CASE / "Resume.antt.in"))
    app = root / "check"
    (app / "src/main.rs").write_text(client())
    shutil.copyfile(CASE / "driver/Lib.antt", app / "proofs/Lib.antt")
    for folder in [path, app]:
        build = folder / "BUILD.bazel"
        build.write_text(once(build.read_text(), 'deps=["//library/std"',
                              f'deps=["//library/std","//{root.name}/inflate_window"'))
    return target


def checksum(root, src, label):
    vector.stage_library(root, src, label)
    adler_assembly.assemble(root)
