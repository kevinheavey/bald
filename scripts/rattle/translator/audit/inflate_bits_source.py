"""Prove an indexed BitReader and expose the original raw reader only in private clients."""
from pathlib import Path
import re

from section_source import checked, once

CASE = Path(__file__).with_name("inflate_bits")
READER = "inflate/bitreader.rs"
DIGEST = "cc247b03ab7ee8339f94ded8ccb6ce5dbc08a4f7f2347123104782ef7d4ec7a7"


def fixture():
    raw = (CASE / "exercise.rs").read_text()
    for old, new in [
        ("    use std::io::Read;\n", ""),
        ("unsafe { r.update_slice(visible.as_ptr(), visible.len()) }", "r.update_slice(visible)"),
        ("unsafe { r.refill() }", "r.refill()"),
        ("unsafe { r.fast(n) }", "r.fast(n)"),
        ("unsafe { r.codes(widths, &mut out) }", "r.codes(widths, &mut out)"),
        ("        assert_eq!(r.as_ptr(), visible[used..].as_ptr());\n", ""),
        ("        assert_eq!(r.as_mut_ptr(), visible[used..].as_ptr() as *mut u8);\n", ""),
    ]:
        raw = once(raw, old, new)
    return raw


def project(raw, library):
    # Represent ptr and end as offsets within the borrowed slice. Omit
    # the two pointer getters. Keep every bit manipulation and read count.
    code = raw[raw.index("#[derive(Debug"):raw.index("    #[inline(always)]\n    pub fn as_ptr")]
    code += raw[raw.index("    #[inline(always)]\n    pub fn as_slice"):raw.index('#[cfg(feature = "std")]')]
    code = once(code, "pub unsafe fn update_slice(&mut self, ptr: *const u8, len: usize) {",
                "pub fn update_slice(&mut self, slice: &'a [u8]) {\n"
                "        let ptr = 0usize;\n        let len = slice.len();")
    for old, new in [
        ("pub(crate) struct", "pub struct"),
        ("ptr: *const u8,", "ptr: usize,"),
        ("end: *const u8,", "end: usize,"),
        ("_marker: PhantomData<&'a [u8]>,", "bytes: &'a [u8],"),
        ("let range = slice.as_ptr_range();", "let range = 0..slice.len();"),
        ("Ord::min(self.ptr.wrapping_add(bytes), self.end)", "usize::min(self.ptr.wrapping_add(bytes), self.end)"),
        ("unsafe { core::slice::from_raw_parts(self.ptr, len) }", "&self.bytes[self.ptr..self.ptr + len]"),
        ("unsafe { *self.ptr }", "self.bytes[self.ptr]"),
        ("unsafe { self.ptr.add(1) }", "self.ptr + 1"),
        ("pub unsafe fn refill(", "pub fn refill("),
        ("unsafe { core::ptr::read_unaligned(self.ptr.cast::<u64>()) }.to_le()",
         "u64::from_le_bytes(self.bytes[self.ptr..self.ptr + 8].try_into().unwrap())"),
        ("unsafe { self.ptr.sub(len as usize) }", "self.ptr - len as usize"),
    ]:
        code = once(code, old, new)
    code = code.replace("_marker: PhantomData,", "bytes: slice,")
    # The std Read body becomes an inherent method to expose its state relation.
    read = raw[raw.index("    fn read("):]
    read = once(read, "fn read(", "pub fn read(")
    read = once(read, "Ord::min", "usize::min")
    read = once(read, "unsafe { core::ptr::copy_nonoverlapping(self.ptr, buf.as_mut_ptr(), number_of_bytes) }",
                "buf[..number_of_bytes].copy_from_slice(&self.bytes[self.ptr..self.ptr + number_of_bytes]);")
    read = once(read, "unsafe { self.ptr.add(number_of_bytes) }", "self.ptr + number_of_bytes")
    compare = (CASE / "compare.rs").read_text()
    code = code.rstrip()[:-1] + read + "\n" + compare.replace(
        "pub unsafe fn", "pub fn").replace("unsafe { self.refill() }", "self.refill()")
    start = library.index("#[derive(Debug, Copy, Clone, PartialEq, Eq)]\n#[repr(i32)]\npub enum ReturnCode")
    end = library.index("\n}", start) + 2
    return library[start:end] + "\n\n" + code


def annotate(raw):
    contracts = (CASE / "Contracts.rt.in").read_text().strip().split("\n\n")
    for item in contracts:
        key, body = item.split("\n", 1)
        name = key.removeprefix("// ")
        code, = re.finditer(r"^    pub fn " + re.escape(name) + r"\(.*\) .*\{$", raw, re.M)
        line = code.group()
        raw = once(raw, line, "    #[total]\n" + line[:-2] + "\n" + body + "\n    {")
    if len(contracts) != 22 or raw.count("pub fn ") != len(contracts) or "unsafe " in raw:
        raise ValueError("review BitReader method coverage")
    return ('#![dialect(Rust)]\n#![targets("x86_64-linux")]\nghost { from native.List use get_or };\n\n' + raw)


def validate(src):
    return checked(src / READER, DIGEST)


def library(src):
    raw = project(validate(src), (src / "lib.rs").read_text())
    return annotate(raw) + "\n" + fixture()


def additions():
    return {
        "lib.rs": "pub use crate::inflate::exercise;\n",
        "inflate.rs": "pub use self::bitreader::exercise;\n",
        READER: (CASE / "compare.rs").read_text() + "\n" + (CASE / "exercise.rs").read_text(),
    }
