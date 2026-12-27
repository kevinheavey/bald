"""Project Flags::for_program on the six-byte GNU driver path.

Normal returns only. On an ASCII Unix basename Path::file_name, to_str
and as_encoded_bytes are identity views. Check the byte dispatch up to
its first mismatch, the suffix test, the single split component and the
exhausted iterator. The outer Option in Lean is failure of this projection.
"""
import re

from driver_eager_population import PathCheck, function, location
from proof_mir import check


def method(mir, module, signature):
    names = re.findall(r"^fn (" + module + r"::<impl at [^>\n]+>::" + re.escape(signature) + r") \{$", mir, re.M)
    check(len(names) == 1, signature)
    return function(mir, names[0].split("(")[0])


def some(p, src, key, ty):
    p.call(f"@{key} = <Option<{ty}> as Try>::branch({src})")
    p.branch(f"@d{key} = discriminant(@{key}); switchInt(move @d{key})", "0",
             cases="0: BB, 1: BB, otherwise: BB")


def basename(body):
    p = PathCheck(body, locals_={"program": "_1", "ret": "_0"})
    some(p, "copy @program", "arg", "&OsStr")
    p.call("@s = copy ((@arg as Continue).0: &std::ffi::OsStr); @path = Path::new::<OsStr>(copy @s)")
    p.call("@base = Path::file_name(copy @path)")
    some(p, "move @base", "file", "&OsStr")
    p.emit("let s ← program")
    p.emit('guard (!s.isEmpty && s != "." && s != ".." && !s.toList.contains \'/\')')
    p.emit("guard (s.toList.all fun c => c.toNat < 128)")
    return p


def name(mir):
    closure = function(mir, "name::{closure#0}")
    site = location(closure)
    c = PathCheck(closure)
    c.call('@suffix = const ".exe"; _0 = core::str::<impl str>::eq_ignore_ascii_case(copy _2, move @suffix)')
    c.read("return;")
    p = basename(function(mir, "name"))
    p.call("@os = copy ((@file as Continue).0: &std::ffi::OsStr); @text = OsStr::to_str(copy @os)")
    some(p, "move @text", "str", "&str")
    p.call("@name = copy ((@str as Continue).0: &str); @len = core::str::<impl str>::len(copy @name)")
    p.call("@cut = core::num::<impl usize>::checked_sub(move @len, const 4_usize)")
    p.branch("@disc = discriminant(@cut); switchInt(move @disc)", "1", "s.toList.length >= 4",
             cases="1: BB, 0: BB, otherwise: BB")
    p.call("@ref = &((@cut as Some).0: usize); @at = copy (*@ref); "
           "@range = std::ops::RangeFrom::<usize> { start: move @at }; "
           "@tail = core::str::<impl str>::get::<std::ops::RangeFrom<usize>>(copy @name, move @range)")
    p.call(f"@test = Option::<&str>::is_some_and::<{site}>(move @tail, const ZeroSized: {site})")
    p.branch("switchInt(move @test)", "0", '(s.toList.drop (s.toList.length - 4)).map Char.toLower == ".exe".toList')
    p.go("@plain = copy @name")
    p.go("@value = copy @plain; @ret = Option::<&str>::Some(move @value)")
    p.read("return;")
    p.emit("pure s")
    return p.lines


def flavor(mir):
    p = basename(function(mir, "flavor"))
    p.call("@os = copy ((@file as Continue).0: &std::ffi::OsStr); @bytes = OsStr::as_encoded_bytes(copy @os)")
    p.emit("let bytes := s.toList.map Char.toNat")
    for size in (8, 4, 6):
        p.branch(f"@len{size} = PtrMetadata(copy @bytes); @eq{size} = Eq(copy @len{size}, const {size}_usize); "
                 f"switchInt(move @eq{size})", "otherwise" if size == 6 else "0", f"bytes.length == {size}")
    for i, byte in enumerate(b"ld.l"):
        p.branch(f"switchInt(copy (*@bytes)[{i} of 6])", "otherwise" if i == 3 else str(byte),
                 f"bytes[{i}]? == some {byte}" if i != 3 else f"bytes[{i}]? != some {byte}",
                 cases=f"{byte}: BB, otherwise: BB")
    p.call("@found = name(copy @program)")
    some(p, "move @found", "text", "&str")
    p.emit("let text ← name program")
    p.call("@name = copy ((@text as Continue).0: &str); @parts = core::str::<impl str>::split::<char>(copy @name, const '-')")
    p.call("@iter = <std::str::Split<'_, char> as IntoIterator>::into_iter(move @parts)")
    p.go("@state = move @iter")
    loop = p.pc
    p.call("@ref = &mut @state; @item = <std::str::Split<'_, char> as Iterator>::next(copy @ref)")
    end, p.pc, _ = p.read("@tag = discriminant(@item); switchInt(move @tag) -> [0: BB, 1: BB, otherwise: BB];")
    p.emit("guard (!text.toList.contains '-')")
    p.emit("let component := text.toList.map Char.toLower")
    for i, word in enumerate(["link", "ld64.lld", "ld64", "darwin", "wasm", "ld.lld", "gnu"]):
        prefix = "@part = copy ((@item as Some).0: &str); " if i == 0 else ""
        p.call(f'{prefix}@word{i} = const "{word}"; @hit{i} = core::str::<impl str>::eq_ignore_ascii_case'
               f'(copy @part, move @word{i})')
        p.branch(f"switchInt(move @hit{i})", "0", f'component == "{word}".toList')
    check(p.pc == loop, "next split component")
    p.pc = end
    p.go("@ret = Option::<Flavor>::None")
    p.read("return;")
    p.emit("pure none")
    return p.lines


PENDING = [
    ("in_lib", "bool"), ("win_sysroot", "Option<String>"), ("vc_tools_dir", "Option<String>"),
    ("vc_tools_version", "Option<String>"), ("win_sdk_dir", "Option<String>"),
    ("win_sdk_version", "Option<String>"), ("dia_sdk_dir", "Option<String>"),
    ("dia_from_sysroot", "bool"), ("reproduce", "bool"), ("link_repro", "Option<PathBuf>"),
]
FLAGS = [("program", "Syntax"), ("native_subsystem", "bool"), ("explicit_os_version", "bool"),
         ("explicit_ref", "bool"), ("explicit_icf", "bool"), ("explicit_debug", "bool"),
         ("gnu", "bool"), ("pending", "lld::Pending")]


def derived(mir, module, ty, fields):
    p = PathCheck(method(mir, module, f"default() -> {ty}"), locals_={"ret": "_0"})
    types = {"Syntax": "Syntax", "bool": "Bool", "Option<String>": "Option String",
             "Option<PathBuf>": "Option String", "lld::Pending": "Pending"}
    values = {"Syntax": ".Native", "bool": "false", "Option<String>": "none",
              "Option<PathBuf>": "none", "lld::Pending": "pendingDefault"}
    short = ty.split("::")[-1]
    for field, kind in fields:
        p.call(f"@{field} = <{kind} as std::default::Default>::default()")
    p.read("@ret = " + ty + " { " + ", ".join(f"{f}: move @{f}" for f, _ in fields) + " }; return;")
    return [f"structure {short} where", *(f"  {field} : {types[kind]}" for field, kind in fields),
            "  deriving DecidableEq", "", f"def {short.lower()}Default : {short} where",
            *(f"  {field} := {values[kind]}" for field, kind in fields), ""]


def for_program(mir):
    promoted = re.findall(r"^const slash::<impl at [^>\n]+>::for_program::promoted\[0\]: &Option<Flavor> = \{.*?^\}",
                          mir, re.M | re.S)
    check(len(promoted) == 1, "for_program promoted Coff")
    PathCheck(promoted[0]).read("@coff = bald_args_spelling::program::Flavor::Coff; "
                                "@some = Option::<Flavor>::Some(move @coff); _0 = &@some; return;")
    p = PathCheck(method(mir, "slash", "for_program(_1: Option<&OsStr>) -> Flags"),
                  locals_={"program": "_1", "ret": "_0"})
    p.call("@flavor = flavor(copy @program)")
    p.emit("let selected ← flavor program")
    p.call("@left = &@flavor; @right = const slash::Flags::for_program::promoted[0]; "
           "@different = <Option<Flavor> as PartialEq>::ne(move @left, move @right)")
    p.branch("switchInt(move @different)", "otherwise", "selected != some Flavor.Coff")
    p.go("@syntax = Syntax::Native")
    p.call("@copy = copy @syntax; @base = <Flags as std::default::Default>::default()")
    fields = [f"{f}: copy (@base.{i}: bool)" for i, (f, _) in enumerate(FLAGS[1:-1], 1)]
    p.read("@ret = Flags { program: move @copy, " + ", ".join(fields) +
           ", pending: move (@base.7: lld::Pending) }; return;")
    p.emit("pure { flagsDefault with program := .Native }")
    return p.lines


def generate(mirs: dict[str, str], checked: bool) -> str:
    spelling = mirs["args-spelling"]
    pe = mirs["args-pe-options"]
    PathCheck(method(pe, "pe", "default() -> Syntax")).read("_0 = Syntax::Native; return;")
    return "\n".join([
        "import Std", "", "namespace DriverCommandInit.Slash", "",
        "inductive Flavor where | Elf | Coff | Macho | Wasm deriving DecidableEq",
        "inductive Syntax where | Native | MsLink | LldLink deriving DecidableEq", "",
        *derived(pe, "lld", "lld::Pending", PENDING), *derived(pe, "slash", "Flags", FLAGS),
        "def name (program : Option String) : Option String := do", *name(spelling), "",
        "def flavor (program : Option String) : Option (Option Flavor) := do", *flavor(spelling), "",
        "def forProgram (program : Option String) : Option Flags := do", *for_program(pe), "",
        "end DriverCommandInit.Slash", "",
    ])


def controls(mirs, checked):
    spelling, pe = mirs["args-spelling"], mirs["args-pe-options"]
    scan = function(spelling, "flavor")
    suffix = function(spelling, "name::{closure#0}")
    choose = method(pe, "slash", "for_program(_1: Option<&OsStr>) -> Flags")
    flags = method(pe, "slash", "default() -> Flags")
    pending = method(pe, "lld", "default() -> lld::Pending")
    cases = [
        ("args-spelling", scan, "const 6_usize", "const 5_usize"),
        ("args-spelling", scan, "[108: bb38, otherwise: bb11]", "[108: bb11, otherwise: bb38]"),
        ("args-spelling", suffix, 'const ".exe"', 'const ".bfd"'),
        ("args-spelling", scan, "const '-'", "const '.'"),
        ("args-spelling", scan, 'const "link"', 'const "ld.bfd"'),
        ("args-spelling", scan, "[0: bb68, otherwise: bb88]", "[0: bb88, otherwise: bb68]"),
        ("args-spelling", scan, "bb71: {\n        _0 = Option::<Flavor>::None", "bb71: {\n        _0 = move _26"),
        ("args-pe-options", choose, "flavor(copy _1)", "flavor(copy _5)"),
        ("args-pe-options", choose, "PartialEq>::ne", "PartialEq>::eq"),
        ("args-pe-options", choose, "[0: bb4, otherwise: bb3]", "[0: bb3, otherwise: bb4]"),
        ("args-pe-options", choose, "Syntax::Native", "Syntax::MsLink"),
        ("args-pe-options", choose, "gnu: copy (_10.6: bool)", "gnu: const true"),
        ("args-pe-options", flags, "explicit_debug: move _6", "explicit_debug: const true"),
        ("args-pe-options", pending, "in_lib: move _1", "in_lib: const true"),
    ]
    for crate, body, before, after in cases:
        check(body.count(before) == 1, before)
        altered = mirs[crate].replace(body, body.replace(before, after), 1)
        try:
            generate({**mirs, crate: altered}, checked)
        except ValueError:
            continue
        raise ValueError(f"missed slash MIR mutation: {after}")
    return len(cases)
