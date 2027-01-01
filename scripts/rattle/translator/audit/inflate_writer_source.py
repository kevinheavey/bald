"""Reflect the selected zlib-rs Writer with initialized vec storage and indexed unaligned loads."""
from hashlib import sha256
from pathlib import Path
import re

from section_source import once

CASE = Path(__file__).with_name("inflate_writer")
WRITER = "inflate/writer.rs"
WRITER_HASH = "ca39d37d8b8a774f9f8f7c92f7561ec60289655aad9c3f029025beb45e99a1c7"
WINDOW_HASH = "6a1a929e8af636a19f3bd1f739ebdcb841e241130f69aad895a96092dbbc82bc"


def validate(src):
    writer = (src / WRITER).read_text()
    window = (src / "inflate/window.rs").read_text()
    # The only changes to these modules in the generated units are the
    # typed reborrow and an unused Debug derive in the application subset.
    ptr = "&*(slice as *const [u8] as *const [MaybeUninit<u8>])"
    original = writer.replace("crate::__codec_bytes(slice)".ljust(len(ptr)), ptr)
    derives = "#[derive(Debug)]"
    restored = window.replace(" " * len(derives) + "\npub struct Window", derives + "\npub struct Window")
    if sha256(original.encode()).hexdigest() != WRITER_HASH or sha256(restored.encode()).hexdigest() != WINDOW_HASH:
        raise ValueError("review the writer, window padding and raw access")
    return writer


def chunks(raw, external):
    start = raw.index("    unsafe fn copy_chunk_unchecked")
    body = raw[start:raw.index("\n}", start)]
    signature, code = body.split("    ) {\n")
    name = "window" if external else "chunk"
    source = "window" if external else "buf"
    extra = "        window: &[u8],\n" if external else ""
    signature = once(signature, "unsafe fn copy_chunk_unchecked", f"fn copy_{name}_unchecked")
    signature = once(signature, "        mut src: *const MaybeUninit<u8>,",
                     f"        buf: &mut [u8],\n{extra}        mut src: usize,")
    signature = once(signature, "mut dst: *mut MaybeUninit<u8>,", "mut dst: usize,")
    # Keep an entire chunk in a temporary array before the store. With a
    # short match, the source and destination vectors can overlap.
    for old, new, count in [
        ("unsafe { src.add(length) }", "src + length", 1),
        ("unsafe { src.add(N) }", "src + N", 2),
        ("unsafe { dst.add(N) }", "dst + N", 2),
        ("unsafe { load_chunk::<N>(src) }", f"load_chunk::<N>({source}, src)", 2),
        ("unsafe { store_chunk::<N>(dst, chunk) }", "store_chunk::<N>(buf, dst, chunk)", 2),
    ]:
        if code.count(old) != count:
            raise ValueError(("review chunk copy", old))
        code = code.replace(old, new)
    return signature + "    ) {\n" + code + "\n"


def methods(raw):
    access = raw[raw.index("    pub fn capacity("):raw.index("    pub fn extend_from_window(")]
    access = access[:access.rindex("    #[inline(always)]")]
    access = once(access, "unsafe { core::slice::from_raw_parts(self.buf.as_ptr().cast(), self.filled) }",
                  "&self.buf[..self.filled]")
    access = once(access, "MaybeUninit::new(byte)", "byte")
    access = once(access, "slice_to_uninit(buf)", "buf")
    copied = raw[raw.index("    fn copy_match_help"):raw.index("    fn copy_chunked_within")]
    copied = copied[:copied.rindex("    #[inline(always)]")]
    return access + copied.replace("Ord::min(", "usize::min(")


def windows(raw):
    start = raw.index("    fn extend_from_window_help")
    code = raw[start:raw.index("    pub fn copy_match(", start)]
    code = code[:code.rindex("    #[inline(always)]")]
    code = code.replace("&super::window::Window", "&[u8]")
    code = once(code, "window.as_slice()[range]", "window[range]")
    code = once(code, "slice_to_uninit(buf)", "buf")
    start = code.index("            // SAFETY:")
    end = code.index("        } else {", start)
    code = (code[:start] + "            Self::copy_window_unchecked::<N>(self.buf.as_mut_slice(), window, "
            "range.start, self.filled, len);\n" + code[end:])
    start = code.index("        unsafe {")
    end = code.index("        self.filled += len;", start)
    return (code[:start] + "        self.buf[self.filled..self.filled + len].copy_from_slice(&window[range]);\n"
            + code[end:])


def within(raw):
    start = raw.index("    fn copy_chunked_within")
    body = raw[start:raw.index("    /// # Safety", start)]
    body = once(body, "[MaybeUninit<u8>]", "[u8]")
    first = body.index("            let ptr = buf.as_mut_ptr();")
    stop = body.index("        } else {", first)
    return body[:first] + "            Self::copy_chunk_unchecked::<N>(buf, start, current, length);\n" + body[stop:]


def project(raw):
    return """#![dialect(Rust)]
#![targets("x86_64-linux")]
ghost { from native.List use get_or };

use core::ops::Range;

pub struct Writer {
    buf: Vec<u8>,
    filled: usize,
}
impl Writer {
""" + methods(raw) + windows(raw) + within(raw) + chunks(raw, False) + chunks(raw, True) + """
}

    fn load_chunk<const N: usize>(buf: &[u8], pos: usize) -> [u8; N] {
        buf[pos..pos + N].try_into().unwrap()
    }
    fn store_chunk<const N: usize>(buf: &mut [u8], pos: usize, chunk: [u8; N]) {
        buf[pos..pos + N].copy_from_slice(&chunk);
    }
"""


def annotate(raw):
    for item in (CASE / "Contracts.rt.in").read_text().strip().split("\n\n"):
        key, body = item.split("\n", 1)
        name = key.removeprefix("// ")
        code, = re.finditer(r"^    (?:pub )?fn " + re.escape(name) + r"\b[^{]* \{$", raw, re.M)
        line = code.group()
        raw = once(raw, line, "    #[total]\n" + line[:-2] + "\n" + body + "\n    {")
    if raw.count("#[total]") != 16 or "unsafe {" in raw:
        raise ValueError("review the projected writer")
    return raw


def fixture():
    raw = (CASE / "exercise.rs").read_text()
    raw = once(raw, "mut history:", "history:")
    start = raw.index("    let mut guarded")
    end = raw.index("    for &(op,", start)
    code = raw[:start] + "    let mut writer = Writer { buf: bytes, filled };\n    let window = history;\n"
    code += raw[end:raw.index("    let total = writer.len();")]
    # Both raw dispatches are checked on the AVX2 + BMI1 + BMI2 host.
    # The indexed program directly exercises the corresponding 32-byte case.
    for name, args in [("copy_match", "arg, len"), ("extend_from_window", "&window, range")]:
        for method in (name, name + "_with_features::<{ CpuFeatures::AVX2 }>"):
            code = once(code, f"writer.{method}({args})", f"writer.{name}_help::<32>({args})")
    return code + "    answers.extend_from_slice(&writer.buf);\n}\n"


def library(src):
    return annotate(project(validate(src))) + "\n" + fixture()


def additions():
    return {
        "lib.rs": "pub use crate::inflate::exercise;\n",
        "inflate.rs": "pub use self::writer::exercise;\n",
        WRITER: (CASE / "exercise.rs").read_text(),
    }
