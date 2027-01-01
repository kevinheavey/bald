"""Project the preallocated ruzstd match path onto one initialized byte allocation."""
from pathlib import Path
import re
import shutil

from section_source import once

CASE = Path(__file__).with_name("ruzstd_history")


def functions(text, name, indent="    "):
    head = re.compile(r"^" + indent + r"(?:pub )?(?:unsafe )?fn " + name + r"\(", re.M)
    start, = head.finditer(text)
    end = text.index("\n" + indent + "}", start.end())
    return text[start.start():end + len(indent) + 2] + "\n"


def convert(text, steps):
    for old, new in steps:
        text = once(text, old, new)
    return text


def packed(ring):
    """Preserve both u128 cases, zero-byte requests and the exact-size fallback."""
    copy = functions(ring, "copy_bytes_overshooting", "")
    # The selected source has two target_feature=sse2 cfg sites
    # folded to true. Retain exactly its selected u128 alias in .rt.
    typed = copy.index("    // By default use usize")
    use = copy.index("    #[cfg(all())]\n    type CopyType = u128;")
    if copy[typed:use].count("type CopyType =") != 2:
        raise ValueError("review the selected copy width")
    copy = copy[:typed] + copy[copy.index("    type CopyType =", use):]
    return "#[inline(always)]\n" + convert(copy, [
        ("unsafe fn copy_bytes_overshooting(", "pub fn copy_bytes_overshooting(\n    data: &mut [u8],"),
        ("*const u8", "usize"),
        ("*mut u8", "usize"),
        ("""dst.0
            .cast::<CopyType>()
            .write_unaligned(src.0.cast::<CopyType>().read_unaligned())""",
         "data.copy_within(src.0..src.0 + COPY_AT_ONCE_SIZE, dst.0);"),
        ("src.0.cast::<CopyType>();", "src.0;"),
        ("src.0.add(copy_multiple).cast::<CopyType>()", "src.0 + copy_multiple"),
        ("dst.0.cast::<CopyType>();", "dst.0;"),
        ("dst_ptr.write_unaligned(src_ptr.read_unaligned());",
         "data.copy_within(src_ptr..src_ptr + COPY_AT_ONCE_SIZE, dst_ptr);"),
        ("src_ptr = src_ptr.add(1);", "src_ptr += COPY_AT_ONCE_SIZE;"),
        ("dst_ptr = dst_ptr.add(1);", "dst_ptr += COPY_AT_ONCE_SIZE;"),
        ("dst.0.copy_from_nonoverlapping(src.0, copy_at_least);",
         "data.copy_within(src.0..src.0 + copy_at_least, dst.0);"),
        # The Rust debug comparison is disabled in release. Make the
        # same slice equality a required theorem postcondition instead.
        ("""
    debug_assert_eq!(
        slice::from_raw_parts(src.0, copy_at_least),
        slice::from_raw_parts(dst.0, copy_at_least)
    );
""", ""),
    ])


def within(ring):
    code = functions(ring, "extend_from_within_unchecked")
    code = re.sub(r"unsafe \{ self.buf.as_ptr\(\).add\((.*?)\) \}(?:.cast_const\(\))?", r"\1", code)
    code = convert(code, [
        ("pub unsafe fn", "pub fn"),
        ("self.buf.as_ptr().cast_const()", "0"),
        ("self.buf.as_ptr()", "0"),
        ("unsafe { src.0.add(after_tail) }", "src.0 + after_tail"),
        ("unsafe { dst.0.add(after_start) }", "dst.0 + after_start"),
    ])
    code, count = re.subn(r"unsafe \{ copy_bytes_overshooting\((.*?)\) \}",
                          r"copy_bytes_overshooting(&mut self.buf, \1);", code)
    if count != 5 or any(s in code for s in ("unsafe {", ".as_ptr()", ".add(")):
        raise ValueError("review ring offsets and copy calls")
    return code


def fields(text, name):
    head = "pub struct " + name + " {"
    start = text.index(head)
    return text[start:text.index("\n}", start) + 2] + "\n"


def shape(ring):
    # The strict client owns exactly cap initialized bytes, including
    # spare bytes. Allocation and deallocation stay in the raw controls.
    result = once(fields(ring, "RingBuffer"), "NonNull<u8>", "Vec<u8>")
    return "\n".join(row for row in result.splitlines() if row.strip() and not row.strip().startswith("//")) + "\n"


def external_bytes(ring):
    # A precondition proves that reserve always takes the no-growth
    # branch. The explicit guard on the other edge must be unreachable.
    reserve = once(functions(ring, "reserve"), "self.reserve_amortized(amount - free);",
                   'panic!("match outside reserved history");')
    parts = convert(functions(ring, "free_slice_parts"), [
        ("*mut u8, usize), (*mut u8", "usize, usize), (usize"),
        ("unsafe { self.buf.as_ptr().add(self.tail) }", "self.tail"),
        ("self.buf.as_ptr()", "0"),
    ])
    extend = convert(functions(ring, "extend"), [
        ("        let ptr = data.as_ptr();\n", ""),
        ("f1_ptr.copy_from_nonoverlapping(ptr, in_f1);",
         "self.buf[f1_ptr..f1_ptr + in_f1].copy_from_slice(&data[..in_f1]);"),
        ("f2_ptr.copy_from_nonoverlapping(ptr.add(in_f1), in_f2);",
         "self.buf[f2_ptr..f2_ptr + in_f2].copy_from_slice(&data[in_f1..]);"),
    ])
    return [reserve, parts, extend]


def library(ring, decode, errors):
    simple = [functions(ring, fn) for fn in ("len", "free", "data_slice_lengths", "free_slice_lengths")]
    # The three functions below do not access the running content hash.
    # Leave that field in the original and generated raw controls only.
    obj = once(fields(decode, "DecodeBuffer"), '    #[cfg(feature = "hash")]\n    pub hash: twox_hash::XxHash64,\n', "")
    methods = [functions(decode, n) for n in ("repeat", "repeat_in_chunks", "repeat_from_dict")]
    start = errors.index("#[derive(Debug)]\n#[non_exhaustive]\npub enum DecodeBufferError")
    issue = errors[start:errors.index("\n}", start) + 2]
    display = errors.index("impl core::fmt::Display for DecodeBufferError")
    issue += "\n" + errors[display:errors.index("\n}", display) + 2] + "\n"
    issue = issue.replace("core::fmt::", "std::fmt::")
    return ("\n" + packed(ring) + "\n" + shape(ring)
            + "\nimpl RingBuffer {\n" + "\n".join([*simple, within(ring), *external_bytes(ring)])
            + "}\n\n" + issue + "\n" + obj + "\nimpl DecodeBuffer {\n" + "\n".join(methods) + "}\n")


def annotate(raw):
    specs = (CASE / "Contracts.rt.in").read_text().strip("\n").split("\n\n")
    repeat = None
    for item in specs:
        key, claims = item.split("\n", 1)
        name = key.removeprefix("// ")
        if name == "repeat":
            repeat = claims[claims.index("        ensures fixed {"):]
        if name == "repeat_from_dict":
            claims = once(claims, "        // Same guarantees as repeat.", repeat)
        if not name.isidentifier() or "ensures" not in claims:
            raise ValueError(("invalid contract", key))
        function = functions(raw, name, "" if name == "copy_bytes_overshooting" else "    ")
        indent = " " * (len(function) - len(function.lstrip()))
        signature, body = function.split(" {\n", 1)
        raw = once(raw, function, indent + "#[total]\n" + signature + "\n" + claims + "\n" + indent + "{\n" + body)
    if raw.count("#[total]") != len(specs) or len(specs) != 12:
        raise ValueError("missing totality contract")
    return '#![dialect(Rust)]\n#![targets("x86_64-linux")]\n' + raw


def instrument(root, package, original):
    """Only append fixture accessors to the raw Rust modules. No method body changes."""
    shutil.copytree(package / "src", root / "src")
    if original:
        shutil.copyfile(package / "Readme.md", root / "Readme.md")
    else:
        shutil.copyfile(package / "BUILD.bazel", root / "BUILD.bazel")
    for file, extra in [
        ("lib.rs", "pub use crate::decoding::decode_buffer::exercise;\n"),
        ("decoding/ringbuffer.rs", (CASE / "raw.rs").read_text()),
        ("decoding/decode_buffer.rs", (CASE / "exercise.rs").read_text()),
    ]:
        path = root / "src" / file
        with path.open("a") as out:
            out.write("\n" + extra)


def fixture():
    # Avoid reserving here. The input owns exactly the initialized backing
    # store. The raw controls above create the same capacity via alloc().
    create = """
    let mut history = DecodeBuffer {
        buffer: RingBuffer { buf: bytes, cap: capacity, head, tail },
        dict_content: dict,
        total_output_counter: count,
        window_size: window,
    };
"""
    text = (CASE / "exercise.rs").read_text()
    start = text.index("    let mut history =")
    end = text.index("    for &(op,", start)
    text = text[:start] + create + text[end:]
    text = once(text, "let (tail, raw) = history.buffer.snapshot(capacity);",
                "assert_eq!(history.buffer.cap, capacity);\n"
                "        let (tail, raw) = (history.buffer.tail, history.buffer.buf.as_slice());")
    return text.replace("alloc::string::", "std::string::")


def stage(root, package):
    src = package / "src/decoding"
    raw = library(*((src / (name + ".rs")).read_text() for name in ("ringbuffer", "decode_buffer", "errors")))
    crate = root / "history"
    (crate / "src").mkdir(parents=True)
    target = crate / "src/lib.rt"
    target.write_text(annotate(raw) + "\n" + fixture())
    for name in ("proofs", "specs"):
        shutil.copytree(CASE / name, crate / name)
    (crate / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_library")\n'
        'rattle_library(name="history", crate_edition="2018", const_eval=True, debug_assertions=False, '
        'deps=["//library/std"], visibility=["//visibility:public"])\n')
    app = root / "check"
    (app / "src").mkdir(parents=True)
    shutil.copyfile(CASE / "client.rs", app / "src/main.rs")
    (app / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_binary")\n'
        'rattle_binary(name="check", crate_edition="2024", const_eval=True, debug_assertions=False, '
        f'proved=True, o3=True, fallback=False, deps=["//library/std", "//{root.name}/history"])\n')
    return target
