"""Reflect the selected fast and slow match branches over the checked Writer projection."""
from hashlib import sha256
from pathlib import Path
import re
import shutil
import textwrap

import inflate_writer_source as writer
from section_source import once


CASE = Path(__file__).with_name("inflate_match")
INFLATE = "c6fd5f36e0c2951f2bc41e9ba20af64eb5edab738737eb96bc2ac4557679fe19"


def validate(src):
    raw = (src / "inflate.rs").read_text()
    if sha256(raw.encode()).hexdigest() != INFLATE:
        raise ValueError("review match decoding and window state")
    for setting in ("state.flags.update(Flags::SANE, true);", "let extra_safe = false;",
                    "const INFLATE_STRICT: bool = false;", "const INFLATE_FAST_MIN_LEFT: usize = 260;",
                    "const INFLATE_FAST_MIN_HAVE: usize = 15;"):
        if raw.count(setting) != 1:
            raise ValueError(("review fast and slow admission", setting))
    return raw


def branch(name, code, signature):
    normalized = re.sub(r"\n[ \t]*\n(?:[ \t]*\n)+", "\n\n", code)
    return (f"#[total]\npub fn {name.lower()}<const N: usize>(\n"
            "    writer: &mut Writer,\n    window: &[u8],\n" + signature + ") -> Exit\n"
            + (CASE / f"{name}.rt.in").read_text() + "{\n" + textwrap.indent(normalized, "    ") + "\n}\n")


def fast(raw):
    start = raw.index("                        let written = writer.len();", raw.index("unsafe fn inflate_fast_help_impl"))
    stop = raw.index("\n                    } else if (op & 64) == 0", start)
    code = textwrap.dedent(raw[start:stop])
    # Ordinary Inflate initializes SANE. No inflateUndermine calls. Keep
    # the matched output and distance error separate from its reporting.
    bad = code.index("        if state.flags.contains(Flags::SANE)")
    end = code.index("\n    }", bad)
    code = code[:bad] + "        return Exit::TooFar;" + code[end:]
    code = once(code, "} else if extra_safe {\n    todo!()\n} else {", "} else {")
    code = once(code, "state.window.have()", "have")
    code = once(code, "let window_next = state.window.next();\n", "")
    code = code.replace("extend_from_window_with_features::<FEATURES>", "extend_from_window_help::<N>")
    code = code.replace("copy_match_with_features::<FEATURES>", "copy_match_help::<N>")
    code = code.replace("&state.window", "window").replace("Ord::min", "usize::min")
    return branch("Fast", code + "\nExit::Done", """    window_size: usize,
    window_next: usize,
    have: usize,
    dist: u16,
    mut len: u16,
""")


def slow_body(code):
    # len_and_friends breaks to its outer dispatcher to continue. The
    # second copy in dispatch continues a local loop. Check their common
    # operation up to and including the match-length decrement.
    code = code.replace("self.writer", "writer")
    start = code.index("if writer.is_full()")
    stop = code.index("if self.length == 0", start)
    body = code[start:stop]
    begin = body.index("traceln!")
    end = body.index("}", body.index("writer.capacity()", begin))
    body = body[:begin] + "return Exit::Short(self.length);\n" + body[end:]
    begin = body.index("if self.flags.contains(Flags::SANE)")
    end = body.index("}", body.index('panic!("INFLATE_ALLOW_INVALID_DISTANCE_TOOFAR_ARRR")', begin))
    body = body[:begin] + "return Exit::TooFar;\n" + body[end:]
    return re.sub(r"\s+", "", body.replace("restore!();", ""))


def slow(raw):
    first, second = raw.split("Mode::Match => {")[1:]
    if slow_body(first) != slow_body(second):
        raise ValueError("slow match copies disagree")
    start = second.index("                        'match_: loop {")
    stop = second.index("\n                    }\n", start)
    code = textwrap.dedent(second[start:stop])
    begin = code.index("        traceln!")
    end = code.index("\n    }", begin)
    code = code[:begin] + "        return Exit::Short(self.length);" + code[end:]
    begin = code.index("            if self.flags.contains(Flags::SANE)")
    end = code.index("\n        }", begin)
    code = code[:begin] + "            return Exit::TooFar;" + code[end:]
    code = code.replace("self.writer", "writer").replace("self.offset", "offset").replace("self.length", "remaining")
    code = once(code, "let wnext = self.window.next();", "")
    code = once(code, "let wsize = self.window.size();", "")
    code = once(code, "self.window.have()", "have")
    code = code.replace("&self.window", "window").replace("Ord::min", "usize::min")
    code = code.replace("extend_from_window(", "extend_from_window_help::<N>(")
    code = code.replace("copy_match(", "copy_match_help::<N>(")
    code = once(code, "break 'blk Mode::Len;", "return Exit::Done;")
    return branch("Slow", code, """    wsize: usize,
    wnext: usize,
    have: usize,
    offset: usize,
    mut remaining: usize,
""")


def library(src):
    raw = validate(src)
    return """#![dialect(Rust)]
#![targets("x86_64-linux")]

use inflate_writer::Writer;
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Exit {
    Done,
    Short(usize),
    TooFar,
}

""" + fast(raw) + "\n" + slow(raw) + (CASE / "pair.rt").read_text()


def stage(root, src):
    # The checked executable needs the same indexed helpers as the writer
    # audit, with the fields and two specialized entry points visible.
    parent = once(writer.library(src), "    buf: Vec<u8>,", "    pub buf: Vec<u8>,")
    parent = once(parent, "    filled: usize,\n}", "    pub filled: usize,\n}")
    for method in ("copy_match_help", "extend_from_window_help"):
        parent = once(parent, f"    fn {method}<", f"    pub fn {method}<")
    writer_dep = f', "//{root.name}/inflate_writer"'
    match_dep = f', "//{root.name}/inflate_match"'
    for assets, code, deps in [(writer.CASE, parent, ""), (CASE, library(src), writer_dep)]:
        path = root / assets.name
        (path / "src").mkdir(parents=True)
        (path / "src/lib.rt").write_text(code)
        for name in ("proofs", "specs"):
            shutil.copytree(assets / name, path / name)
        (path / "BUILD.bazel").write_text(
            'load("//bazel:rules.bzl", "rattle_library")\n'
            f'rattle_library(name="{path.name}", crate_edition="2021", const_eval=True, debug_assertions=False, '
            f'deps=["//library/std"{deps}], visibility=["//visibility:public"])\n')
    app = root / "check"
    (app / "src").mkdir(parents=True)
    shutil.copyfile(CASE / "client.rs", app / "src/main.rs")
    shutil.copytree(CASE / "driver", app / "proofs")
    (app / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_binary")\n'
        'rattle_binary(name="check", crate_edition="2024", const_eval=True, debug_assertions=False, '
        f'proved=True, o3=True, fallback=False, deps=["//library/std"{writer_dep}{match_dep}])\n')
    return root / CASE.name / "src/lib.rt"
