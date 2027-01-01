"""Translate private ring addresses to checked byte offsets in the full selected decoder."""
import re

import ruzstd_history_source as history
from ruzstd_history_source import functions
from section_source import checked, once
from shard_release import section

RING = "4edf1cfe4fc3031ee11f859eb6df51bb0f8249ff981a5feea81366c67837645f"


def grow(text):
    body = functions(text, "reserve_amortized")
    remove = section(body, "        // SAFETY: if we were", "        // Always have")
    body = once(body, remove, "")
    body = once(body, "let new_layout", "let _new_layout")
    alloc = section(body, "        // alloc the new memory", "        // If we had data")
    body = once(body, alloc, """        let mut new_buf = Vec::new();
        new_buf.try_reserve_exact(new_cap).ok().expect("Allocating new space for the ringbuffer failed");
        new_buf.resize(new_cap, 0);

""")
    copy = section(body, "            unsafe {", "            // SAFETY: Upholds invariant 3")
    return once(body, copy, """            new_buf[..s1_len].copy_from_slice(&self.buf[s1_ptr..s1_ptr + s1_len]);
            new_buf[s1_len..s1_len + s2_len].copy_from_slice(&self.buf[s2_ptr..s2_ptr + s2_len]);

""")


def mark_parts(text):
    data = functions(text, "data_slice_parts")
    return history.convert(data, [
        ("*const u8, usize), (*const u8", "usize, usize), (usize"),
        ("unsafe { self.buf.as_ptr().add(self.head) }", "self.head"),
        ("self.buf.as_ptr()", "0"),
    ])


def alternate(text):
    # Retain the alternative implementation and each of the three
    # private copy strategies, including offset arithmetic and checks.
    body = functions(text, "extend_from_within_unchecked_branchless")
    body = once(body, "self.buf.as_ptr().add(self.cap) > f1_ptr.add(m1_in_f1 + m2_in_f1)",
                "self.cap > f1_ptr + m1_in_f1 + m2_in_f1")
    body = once(body, "self.buf.as_ptr().add(self.cap) > f2_ptr.add(m1_in_f2 + m2_in_f2)",
                "self.cap > f2_ptr + m1_in_f2 + m2_in_f2")
    body = once(body, "copy_with_checks(\n", "copy_with_checks(\n            &mut self.buf,\n")
    return history.convert(body, [
        ("pub unsafe fn", "pub fn"),
        ("s1_ptr.add(start_in_s1)", "s1_ptr + start_in_s1"),
        ("s2_ptr.add(start_in_s2)", "s2_ptr + start_in_s2"),
    ])


def copies(text):
    body = section(text, "#[allow(dead_code)]\n#[inline(always)]\n#[allow(clippy::too_many_arguments)]\nunsafe fn copy_without_checks", "#[cfg(test)]")

    def call(m):
        dst, a, src, b, n = m.groups()
        target = f"{dst} + {a}" if a else dst
        first = f"{src} + {b}" if b else src
        return f"buf.copy_within({first}..{first} + {n}, {target});"

    body, n = re.subn(r"(f[12]_ptr)(?:\s*\.add\((\w+)\))?\s*\.copy_from_nonoverlapping\("
                       r"(m[12]_ptr)(?:\.add\((\w+)\))?, (\w+)\);", call, body)
    if n != 28:
        raise ValueError("review branchless copy variants")
    body = body.replace("unsafe fn ", "fn ").replace("    m1_ptr: *const u8,", "    buf: &mut [u8],\n    m1_ptr: usize,")
    body = body.replace("*const u8", "usize").replace("*mut u8", "usize")
    return body.replace("core::hint::unreachable_unchecked()", "unreachable!()")


def source(path):
    text = checked(path, RING)
    body = section(text, "impl RingBuffer {", "impl Drop for RingBuffer")
    _, free, extend = history.external_bytes(text)
    for name, result in [
        ("data_slice_parts", mark_parts(text)), ("free_slice_parts", free),
        ("reserve_amortized", grow(text)), ("extend", extend),
        ("extend_from_within_unchecked", history.within(text)),
        ("extend_from_within_unchecked_branchless", alternate(text)),
    ]:
        body = once(body, functions(text, name), result)
    body = history.convert(body, [
        ("NonNull::dangling()", "Vec::new()"),
        ("unsafe { self.buf.as_ptr().add(self.tail).write(byte) };", "self.buf[self.tail] = byte;"),
        ("unsafe { self.buf.as_ptr().add(idx).read() }", "self.buf[idx]"),
        ("slice::from_raw_parts(s1.0, s1.1)", "&self.buf[s1.0..s1.0 + s1.1]"),
        ("slice::from_raw_parts(s2.0, s2.1)", "&self.buf[s2.0..s2.0 + s2.1]"),
        ("ptr1.write_bytes(fill_with, fill1);", "self.buf[ptr1..ptr1 + fill1].fill(fill_with);"),
        ("ptr2.write_bytes(fill_with, fill2);", "self.buf[ptr2..ptr2 + fill2].fill(fill_with);"),
        ("ptr1.write_bytes(0, fill1);", "self.buf[ptr1..ptr1 + fill1].fill(0);"),
        ("ptr2.write_bytes(0, fill2);", "self.buf[ptr2..ptr2 + fill2].fill(0);"),
        ("slice::from_raw_parts_mut(ptr1, fill1)", "&mut self.buf[ptr1..ptr1 + fill1]"),
        ("slice::from_raw_parts_mut(ptr2, fill2)", "&mut self.buf[ptr2..ptr2 + fill2]"),
    ])
    body = once(body, "unsafe { self.extend_from_within_unchecked(start, len) }",
                "self.extend_from_within_unchecked(start, len)")
    body = body.replace("unsafe {", "{")
    tests = text[text.index("#[cfg(test)]"):]
    result = """use crate::io::Read;
use alloc::vec::Vec;
use core::alloc::Layout;

""" + history.shape(text) + "\n" + body + history.packed(text) + "\n" + copies(text) + tests
    if any(t in result for t in ("unsafe {", "NonNull", "copy_from_nonoverlapping", ".as_ptr()", "*mut", "*const")):
        raise ValueError("unconverted ring memory operations")
    return result


def decode(text):
    # The private ring method is safe after conversion. Remove only the
    # two resulting empty unsafe scopes, preserving their statements.
    for count, indent in [("chunksize", 12), ("match_length", 16)]:
        block = ("unsafe {\n" + " " * (indent + 4) + "self.buffer\n" + " " * (indent + 8)
                 + f".extend_from_within_unchecked(start_idx, {count})\n" + " " * indent + "};")
        text = once(text, block, f"self.buffer.extend_from_within_unchecked(start_idx, {count});")
    return text
