"""Compare ELF, Mach-O, COFF and import-library output of two local Bald executables."""
from hashlib import sha256
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from byte_program import executable_hash


def assemble(triple, source):
    return subprocess.run(["llvm-mc", "-triple", triple, "-filetype=obj", "-o", "-"],
                          input=source, stdout=subprocess.PIPE, check=True).stdout


def run(exe, args, work, sources):
    work.mkdir()
    for name, contents in sources.items():
        (work / name).write_bytes(contents)
    env = dict(os.environ, BALD_CACHE="0", BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL="0", LC_ALL="C")
    process = subprocess.run([exe, *args], cwd=work, env=env, timeout=60, capture_output=True)
    if process.returncode not in (0, 1) or (process.returncode and not process.stderr) or b"panicked at" in process.stderr:
        raise RuntimeError(f"abnormal exit from {exe} {args}: {process.returncode} {process.stderr!r}")
    files = {}
    for p in work.iterdir():
        if p.is_symlink() or not p.is_file():
            raise ValueError(f"unexpected linker output {p.name}")
        files[p.name] = p.read_bytes()
    for name, original in sources.items():
        if files.pop(name) != original:
            raise ValueError(f"changed linker input {name}")
    for path in work.iterdir():
        path.unlink()
    work.rmdir()
    return process.returncode, process.stdout, process.stderr, files


def check(programs, folder, key, args, sources, expected):
    first = run(programs[0], args, folder, sources)
    for exe in (programs[1], programs[0], programs[1]):
        actual = run(exe, args, folder, sources)
        if first != actual:
            field = next(k for k, a, b in zip(["exit", "stdout", "stderr", "files"], first, actual) if a != b)
            raise ValueError(f"{key} changed {field}")
    status, _, error, files = first
    if (status == 0) != expected:
        raise RuntimeError(f"review original {key} result {status} {error!r}")
    if status:
        verify_error(key, error)
        if files:
            raise ValueError(f"unexpected output from failed link {key}: {sorted(files)}")
    if not status and (not files or not all(files.values())):
        raise ValueError(f"no image for {key}")
    print(json.dumps(dict(case=key, status=status, stderr=sha256(error).hexdigest(),
                          files={k: sha256(v).hexdigest() for k, v in sorted(files.items())})), flush=True)
    return files if not status else None


def verify_error(key, error):
    kind = b"invalid-input"
    if key.endswith(("/require/THREE", "/roots/missing", "/roots/collision")) or "/byte-nodes/require/" in key:
        kind = b"symbol-resolution"
    elif (key.startswith("macho/") or key.endswith("/versions/absent") or key == "ld.bfd/versions/absent-binary"
          or "/cpp/" in key and key.split("/")[-1] in ("quoted-glob", "missing", "invalid-bytes", "hex-text", "wrong-node")):
        kind = b"invalid-invocation"
    if b"bald: error[" + kind + b"]: " not in error:
        raise ValueError(f"unexpected error for {key}: {error!r}")


EXPORTS = (b"alpha", b"alpha_1", b"alpha_9", b"alpha_x", b"alpha_*", b"data", b"raw_\xff")


def elf_object():
    source = bytearray()
    for i, name in enumerate(EXPORTS):
        source.extend(b'.section .text.' + str(i).encode() + b',"ax",@progbits\n')
        source.extend(b'.globl "' + name + b'"\n"' + name + b'":\n')
        source.extend(b"mov $" + str(i).encode() + b", %eax\nret\n")
    return assemble("x86_64-unknown-linux-gnu", source)


def exported_symbols(table, wanted):
    """Compare the raw input spellings and default versions, counting duplicates."""
    lines = table.splitlines()
    header, = (line for line in lines if line.startswith(b"Symbol table '.dynsym' contains "))
    count = int(header.split()[-2])
    rows = [line.split() for line in lines if line.lstrip()[:1].isdigit()]
    if not rows or len(rows) != count or any(
            len(row) < 7 or row[0] != f"{index}:".encode() for index, row in enumerate(rows)):
        raise ValueError("incomplete dynamic symbol table")
    exports = []
    for fields in rows[1:]:
        if len(fields) < 8:
            raise ValueError("missing name in dynamic symbol table")
        exports.append(fields[7])
    if sorted(exports) != sorted(wanted):
        raise ValueError(f"expected {wanted!r}, got {exports!r}")


def dynamic(image, wanted, mode, *versions):
    if not image.startswith(b"\x7fELF"):
        raise ValueError("missing ELF output")
    symbols = subprocess.run(["llvm-readelf", "-W", "--dyn-syms", "-"],
                             input=image, stdout=subprocess.PIPE, check=True).stdout
    # GNU also emits a symbol for each version definition.
    definitions = [name + b"@@" + name for name in versions] if mode == "ld.bfd" else []
    exported_symbols(symbols, [*wanted, *definitions])


def elf(programs, folder):
    obj = elf_object()
    # Compare against the selected Rust VersionScript classifier for
    # this same set of names. Empty exports and rejected scripts differ.
    plain, one, nine, letter, literal, _, raw = EXPORTS
    digits = (one, nine)
    suffix = (*digits, letter, literal)
    versions = [
        ("literal", b"BASE { global: alpha; local: *; };"),
        ("classes", b"BASE { global: alpha_[0-9]; local: *; };"),
        ("star", b"BASE { global: alpha*; local: *; };"),
        ("quoted", b'BASE { global: "alpha_*"; local: *; };'),
        ("escape", b"BASE { global: alpha_\\*; local: *; };"),
        ("question", b"BASE { global: alpha_?; local: *; };"),
        ("negated", b"BASE { global: alpha_[!a-z]; local: *; };"),
        ("collating", b"BASE { global: alpha_[[:digit:]]; local: *; };"),
        ("binary", b"BASE { global: raw_\xff; local: *; };"),
        ("quoted-binary", b'BASE { global: "raw_\xff"; local: *; };'),
        ("inherit", b"V0 { global: alpha; }; V1 { global: alpha*; local: *; } V0;"),
        ("unterminated", b'BASE { global: "alpha; };'),
        ("brace", b"BASE { global: alpha;"),
        ("range", b"BASE { global: alpha_[z-a]; local: *; };"),
        ("nested", b"BASE { global: alpha_[; local: *; };"),
        ("zero", b"BASE { global: alpha\0x; local: *; };"),
    ]
    for mode in ("ld.bfd", "ld.lld"):
        gnu = mode == "ld.bfd"
        names = {
            "literal": (plain,), "classes": digits, "star": (plain, *suffix),
            "quoted": (literal,) if gnu else suffix, "escape": (literal,), "question": suffix,
            "negated": (*digits, literal), "quoted-binary": (raw,),
        }
        if gnu:
            names.update(binary=(), range=(), nested=())
        expected = {key: [symbol + b"@@BASE" for symbol in items] for key, items in names.items()}
        expected["inherit"] = [plain + b"@@V0", *(symbol + b"@@V1" for symbol in suffix)]
        base = ["-flavor", mode, "--no-fork", "-shared", "-o", "image.so", "input.o"]
        for name, script in versions:
            files = check(programs, folder, f"{mode}/{name}", [*base, "--version-script=exports"],
                          {"input.o": obj, "exports": script}, name in expected)
            if files is not None:
                nodes = (b"V0", b"V1") if name == "inherit" else (b"BASE",)
                dynamic(files["image.so"], expected[name], mode, *nodes)
        for name, pattern in (("ordered", b"SORT_BY_NAME(.text.*)"), ("digits", b".text.[0-3]"),
                              ("raw", b".text.\xff"), ("bad", b"SORT_BY_NAME(")):
            script = b"SECTIONS { .a : { *(" + pattern + b") } .b : { *(.text*) } }"
            files = check(programs, folder, f"{mode}/sections/{name}", [*base, "-T", "layout"],
                          {"input.o": obj, "layout": script}, name in ("ordered", "digits"))
            if files is not None:
                dynamic(files["image.so"], EXPORTS, mode)
        for name, later in [
            ("parent", b"V1 { global: alpha_?; local: *; } V0;"),
            ("duplicate", b"V0 { global: alpha_1; };"),
            ("anonymous", b"{ global: data; };"),
            ("malformed", b"V1 { global: alpha_1;"),
        ]:
            first = b"V0 { global: alpha; }; # end of first file"
            ok = name == "parent" or (not gnu and name != "malformed")
            for kind, arg, extra in [
                ("files", "--version-script=later", {"later": later}),
                ("positional", "implicit.ld", {"implicit.ld": b"VERSION { " + later + b" }"}),
            ]:
                files = check(programs, folder, f"{mode}/{kind}/{name}", [*base, "--version-script=first", arg],
                              {"input.o": obj, "first": first, **extra}, ok)
                if files is not None:
                    wanted = expected["inherit"]
                    if name != "parent":
                        tagged = [plain, one] if name == "duplicate" else [plain]
                        wanted = [s + b"@@V0" if s in tagged else s for s in EXPORTS]
                    dynamic(files["image.so"], wanted, mode, b"V0", b"V1")
        versions_and_imports(programs, folder, mode)
        raw_versions(programs, folder, mode)
        cpp_symbols(programs, folder, mode)


def cpp_symbols(programs, folder, mode):
    # The strings being matched in an extern block and the bytes retained
    # for the dynamic symbol table are different. Include overloads and a
    # pre-versioned definition for the exact-name validation pass.
    source = b"""
        .text
        .globl _Z1fv, _Z1fi, _Z1gv, literal
    _Z1fv: ret
    _Z1fi: ret
    _Z1gv: ret
    literal: ret
    """
    triple = "x86_64-unknown-linux-gnu"
    obj = assemble(triple, source)
    decorated = assemble(triple, source + b".symver _Z1fi,_Z1fi@@API,remove\n")
    args = ["-flavor", mode, "--no-fork", "-shared", "-o", "cpp.so", "cpp.o",
            "--no-undefined-version", "--version-script=versions"]
    integer = [b"_Z1fi"]
    for key, rule, wanted in [
        ("exact", b'"f(int)"', integer),
        ("empty-args", b'"f()"', [b"_Z1fv"]),
        ("both", b'f*', [b"_Z1fi", b"_Z1fv"]),
        ("quoted-glob", b'"f*"', None),
        ("missing", b'"f(long)"', None),
        ("invalid-bytes", b'"f(\xff)"', None),
        ("hex-text", b'"f(\\xff)"', None),
        ("unterminated", b'"f(int)', None),
        ("class", b'[fg]*', [b"_Z1fi", b"_Z1fv", b"_Z1gv"]),
        ("single-escape", br'f\(int\)', None),
        ("escaped", br'f\\(int\\)', None),
        ("pre-versioned", b'"f(int)"', integer),
        ("wrong-node", b'"f(int)"', integer if mode == "ld.lld" else None),
    ]:
        node = b"OTHER" if key == "wrong-node" else b"API"
        script = node + b' { global: extern "C++" { ' + rule + b'; }; local: *; };'
        if key == "wrong-node":
            script += b' API {};'
        selected = decorated if key in ("pre-versioned", "wrong-node") else obj
        files = check(programs, folder, f"{mode}/cpp/{key}", args,
                      {"cpp.o": selected, "versions": script}, wanted is not None)
        if files is not None:
            dynamic(files["cpp.so"], [s + b"@@API" for s in wanted], mode, b"API")


def versions_and_imports(programs, folder, mode):
    # Exercise the downstream resolution, undefined-name diagnostics,
    # dynamic string offsets, version definitions and version requirements.
    triple = "x86_64-unknown-linux-gnu"
    obj = assemble(triple, b"""
        .text
        .globl first, second
        .type first,@function
        .type second,@function
    first: mov $1, %eax
        ret
    second: mov $2, %eax
        ret
        .symver first,api@ONE,remove
        .symver second,api@@TWO,remove
    """)
    base = ["-flavor", mode, "--no-fork", "-shared", "-o", "api.so", "api.o", "--version-script=versions"]
    simple = b"ONE {}; TWO {} ONE;"
    for name, versions, args, ok in [
        ("inherited", simple, [], True),
        ("duplicate", b"ONE { api; }; TWO { api; } ONE;", [], True),
        ("unlisted", b"ONE {};", [], False),
        ("orphan", b"ONE {}; TWO {} UNKNOWN;", [], mode == "ld.lld"),
        ("unused", b"UNUSED {}; " + simple, [], True),
        ("absent", b"ONE { absent; }; TWO {} ONE;", ["--no-undefined-version"], False),
        ("absent-binary", b"ONE { absent_\xff; }; TWO {} ONE;", ["--no-undefined-version"], False),
        ("local", b"ONE { local: api; }; TWO {} ONE;", [], True),
    ]:
        files = check(programs, folder, f"{mode}/versions/{name}", [*base, *args],
                      {"api.o": obj, "versions": versions}, ok)
        if files is None:
            continue
        lib = files["api.so"]
        wanted = [b"api@ONE", b"api@@TWO"]
        if name == "local":
            wanted = [b"api@@TWO"] if mode == "ld.bfd" else []
        nodes = (b"UNUSED",) if name == "unused" else ()
        dynamic(lib, wanted, mode, b"ONE", b"TWO", *nodes)
        if name != "inherited":
            continue
        for target in ("ONE", "TWO", "THREE"):
            client = assemble(triple, b"""
                .text
                .globl use_both
            use_both: call api@PLT
                jmp selected@PLT
                .symver selected,api@""" + target.encode() + b"\n")
            result = check(programs, folder, f"{mode}/require/{target}",
                           ["-flavor", mode, "--no-fork", "-shared", "-z", "defs", "-o", "use.so", "use.o", "api.so"],
                           {"use.o": client, "api.so": lib}, target != "THREE")
            if result is not None:
                requirements = subprocess.run(["llvm-readelf", "--version-info", "-"], input=result["use.so"],
                                              stdout=subprocess.PIPE, check=True).stdout
                version_names(requirements, {target.encode(), b"TWO"}, b"api.so")


def version_names(table, wanted, provider=None):
    """Account for each name in a definition or requirement table, even duplicate bytes."""
    def records(key):
        return sorted(line.split(key, 1)[1].strip().split(b" ", 1)[0] for line in table.splitlines() if key in line)

    if records(b" File: ") != ([] if provider is None else [provider]) or records(b" Name: ") != sorted(wanted):
        raise ValueError(f"unexpected version names for {provider!r}: {table!r}")


def raw_versions(programs, folder, mode):
    # These three spellings have the same lossy display. Exercise the
    # byte keys in a second link, where they come from ELF string tables.
    triple = "x86_64-unknown-linux-gnu"
    suffixes = (b"\xff", b"\xfe", b"\xef\xbf\xbd")
    names = [b"raw_" + s for s in suffixes]
    obj = assemble(triple, b'.text\n' + b''.join(
        b'.globl "' + n + b'"\n.type "' + n + b'",@function\n"' + n + b'":ret\n' for n in names))
    args = ["-flavor", mode, "--no-fork", "-shared", "--no-undefined-version",
            "-o", "test.so", "test.o", "--version-script=vs"]
    prefix = f"{mode}/byte-nodes"
    quoted = [b'"V_' + s + b'"' for s in suffixes]
    numbered = [b"V0", b"V1", b"V2"]
    lld = mode == "ld.lld"
    for key, tags, nodes in [
        ("plain", [b"V_\xff"], [] if lld else [b"V_"]),
        ("quoted", quoted[:1], quoted[:1] if lld else [b"V_"]),
        ("three", quoted, quoted if lld else []),
        ("numbered", numbered, numbered),
    ]:
        # In GNU mode the three quoted labels collapse to the same tag.
        # In LLVM mode a quoted name keeps its delimiters in .dynstr.
        script = b" ".join(tag + b' { global: "' + name + b'";' +
                           (b" local: *;" if len(tags) == 1 else b"") + b" };"
                           for tag, name in zip(tags, names))
        files = check(programs, folder, f"{prefix}/{key}", args, {"test.o": obj, "vs": script}, bool(nodes))
        if files is None:
            continue
        image = files["test.so"]
        exported = dict(zip(names, nodes))
        dynamic(image, [n + b"@@" + v for n, v in exported.items()], mode, *nodes)
        definitions = subprocess.run(["llvm-readelf", "--version-info", "-"], input=image,
                                     stdout=subprocess.PIPE, check=True).stdout
        version_names(definitions, [b"test.so", *nodes])
        for case, imports in [("one", names[:1]), ("pair", names[1:]), ("all", names), ("missing", [b"raw_\xfd"])]:
            client = assemble(triple, b".text\n.globl caller\ncaller:\n" +
                              b"".join(b'call "' + name + b'"@PLT\n' for name in imports) + b"ret\n")
            linked = check(programs, folder, f"{prefix}/require/{key}/{case}",
                           ["-flavor", mode, "--no-fork", "-shared", "-z", "defs", "-o", "use.so", "use.o", "test.so"],
                           {"use.o": client, "test.so": image}, all(name in exported for name in imports))
            if linked is None:
                continue
            wanted = [name + b"@" + exported[name] for name in imports]
            dynamic(linked["use.so"], [*wanted, b"caller"], mode)
            table = subprocess.run(["llvm-readelf", "--version-info", "-"], input=linked["use.so"],
                                   stdout=subprocess.PIPE, check=True).stdout
            version_names(table, [exported[name] for name in imports], b"test.so")


def coff_names(files, entries, imports):
    """Keep the export address, ordinal and archive spelling checks separate."""
    dll, archive = files["sample.dll"], files["sample.lib"]
    if not dll.startswith(b"MZ") or not archive.startswith(b"!<arch>\n"):
        raise ValueError("missing COFF export or archive")
    table = subprocess.run(["llvm-readobj", "--coff-exports", "-"], input=dll,
                           stdout=subprocess.PIPE, check=True).stdout
    exports = []
    for entry in table.split(b"Export {\n")[1:]:
        ordinal, name, rva, _ = entry.split(b"\n", 3)
        if not ordinal.startswith(b"  Ordinal: ") or not name.startswith(b"  Name: ") or not rva.startswith(b"  RVA: "):
            raise ValueError(f"unexpected export {entry!r}")
        exports.append((int(ordinal.split()[-1]), name.removeprefix(b"  Name: "), int(rva.split()[-1], 16)))
    table = subprocess.run(["llvm-nm", "--just-symbol-name", "--defined-only", "-"], input=archive,
                           stdout=subprocess.PIPE, check=True).stdout
    members = sorted(line[6:] for line in table.splitlines() if line.startswith(b"__imp_"))
    if entries != exports or sorted(imports) != members:
        raise ValueError(f"unexpected DLL or archive names {exports!r}, {members!r}")


def coff(programs, folder):
    triple = "x86_64-pc-windows-msvc"
    obj = assemble(triple, b".text\n.globl alpha, beta\nalpha: ret\nbeta: ret\n")
    caller = assemble(triple, b".text\n.globl entry\nentry: jmpq *__imp_alpha(%rip)\n")
    base = ["-flavor", "link", "--no-fork", "/machine:x64", "/nodefaultlib", "/timestamp:0"]
    args = [*base, "/dll", "/noentry", "/out:sample.dll", "/implib:sample.lib", "/def:module.def", "input.obj"]
    for key, entries, ok in [
        ("basic", b"alpha\nbeta\n", True), ("alias", b"listed=alpha @3\nbeta @8 NONAME\n", True),
        ("quoted", b'"alpha"\r\nbeta PRIVATE\r\n', True), ("raw", b"alias_\xff=alpha\n", True),
        ("bad-ordinal", b"alpha @987654321\n", False), ("missing", b"missing_symbol\n", False),
    ]:
        files = check(programs, folder, f"coff/{key}", args,
                      {"input.obj": obj, "module.def": b"LIBRARY sample\nEXPORTS\n" + entries}, ok)
        if files is None:
            continue
        if key == "alias":
            gaps = [(i, b"", 0) for i in range(4, 8)]
            coff_names(files, [(3, b"listed", 0x1000), *gaps, (8, b"", 0x1001)], [b"listed", b"beta"])
        elif key == "raw":
            coff_names(files, [(1, b"alias_\xff", 0x1000)], [b"alias_\xff"])
        else:
            imports = [b"alpha"] if key == "quoted" else [b"alpha", b"beta"]
            coff_names(files, [(1, b"alpha", 0x1000), (2, b"beta", 0x1001)], imports)
        if key == "basic":
            result = check(programs, folder, "coff/import",
                           [*base, "/out:main.exe", "/entry:entry", "/subsystem:console", "call.obj", "sample.lib"],
                           {"call.obj": caller, "sample.lib": files["sample.lib"]}, True)
            if b"sample.dll" not in result["main.exe"] or b"alpha" not in result["main.exe"]:
                raise ValueError("expected a live import")
    for key, directives in [
        ("same", b"/export:alpha /export:beta"),
        ("conflict", b"/export:alpha=beta"),
        ("ordinal", b"/export:beta,@9,NONAME"),
    ]:
        directive = assemble(triple, b'.section .drectve,"yn"\n.ascii " ' + directives + b' "\n')
        files = check(programs, folder, f"coff/merge/{key}", [*args, "requests.obj"],
                      {"input.obj": obj, "module.def": b"EXPORTS\nalpha\nbeta\n", "requests.obj": directive}, True)
        alpha = 0x1001 if key == "conflict" else 0x1000
        coff_names(files, [(1, b"alpha", alpha), (2, b"beta", 0x1001)], [b"alpha", b"beta"])
    arm64ec(programs, folder)
    coff_suffixes(programs, folder)
    archive_roots(programs, folder)
    import_roots(programs, folder, base, triple)


def check_imports(table, expected):
    """Compare raw names, order, hints and ordinal-only imports."""
    lines = table.splitlines()
    modules = [line[8:] for line in lines if line.startswith(b"  Name: ")]
    wanted = [name + f" ({hint})".encode() for name, hint in expected]
    symbols = [line[10:] for line in lines if line.startswith(b"  Symbol: ")]
    if (lines.count(b"Format: COFF-x86-64") != 1 or lines.count(b"Import {") != int(bool(expected))
            or modules != ([b"sample.dll"] if expected else []) or symbols != wanted):
        raise ValueError(f"unexpected COFF imports {modules!r} {symbols!r}, wanted {wanted!r}")


def import_roots(programs, folder, base, triple):
    # An import-only DLL needs the optional roots even when there is no
    # ordinary object. Data has an __imp_ name but no direct code thunk.
    code = assemble(triple, b".text\n.globl alpha,beta,entry\nalpha: ret\nbeta: ret\nentry: ret\n"
                           b".data\n.globl value\nvalue:.long 14\n")
    defs = (b"LIBRARY sample\nEXPORTS\nalpha @1\nbeta @2 NONAME\nvalue @3 DATA\n"
            b"alias_\xff=alpha @4\nalias_\xfe=beta @5\nalias_\xef\xbf\xbd=alpha @6\n")
    files = check(programs, folder, "coff/imports/provider",
                  [*base, "/dll", "/noentry", "/out:sample.dll", "/implib:sample.lib", "/def:module.def", "input.obj"],
                  {"input.obj": code, "module.def": defs}, True)
    raw = [(b"alias_\xfe", 5), (b"alias_\xff", 4)]
    replacement = (b"alias_\xef\xbf\xbd", 6)
    alpha, ordinal, data = (b"alpha", 1), (b"", 2), (b"value", 3)
    coff_names(files, [(1, b"alpha", 0x1000), (2, b"", 0x1001), (3, b"value", 0x3000),
                       (4, raw[1][0], 0x1000), (5, raw[0][0], 0x1001), (6, replacement[0], 0x1000)],
               [b"alpha", b"beta", b"value", raw[0][0], raw[1][0], replacement[0]])
    entry = assemble(triple, b".text\n.globl entry\nentry: ret\n")

    def link(mode, obj, key, flags, want):
        inputs = {"sample.lib": files["sample.lib"]}
        args = ["/dll", "/noentry"] if obj is None else ["/entry:entry", "/subsystem:console", "main.obj"]
        if obj is not None:
            inputs["main.obj"] = obj
        result = check(programs, folder, f"coff/imports/{mode}/roots/{key}",
                       [*base, *args, "/out:main.exe", "/opt:ref", "sample.lib", *flags], inputs, want is not None)
        if result is not None:
            table = subprocess.run(["llvm-readobj", "--coff-imports", "-"], input=result["main.exe"],
                                   stdout=subprocess.PIPE, check=True).stdout
            check_imports(table, want)

    for mode, obj in [("dll", None), ("exe", entry)]:
        for key, flags, want in [
            ("none", [], []),
            ("optional", ["/includeoptional:alpha", "/includeoptional:absent"], [alpha]),
            ("absent", ["/includeoptional:absent"], []),
            ("ordinal", ["/includeoptional:beta"], [ordinal]),
            ("no-thunk", ["/includeoptional:value"], []),
            ("data", ["/includeoptional:__imp_value"], [data]),
            ("byte", ["/includeglob:alias_?"], raw),
            ("iat-byte", ["/includeglob:__imp_alias_?"], raw),
            ("replacement", ["/includeoptional:alias_\ufffd"], [replacement]),
            ("iat", ["/includeglob:__imp_*"], [replacement, *raw, alpha, ordinal, data]),
            ("overlap", ["/includeoptional:alpha", "/includeoptional:__imp_alpha", "/includeglob:alias_??*",
                         "/includeoptional:value", "/includeoptional:__imp_value"], [replacement, alpha, data]),
            ("missing", ["/include:absent"], None),
        ]:
            link(mode, obj, key, flags, want)
    link("local", code, "overridden", ["/includeoptional:alpha"], [])
    link("local", code, "collision", ["/includeglob:__imp_*"], None)


def archive_roots(programs, folder):
    # Keep one object per spelling. A verbose diagnostic may replace
    # invalid UTF-8, so inspect the section contents of the image too.
    triple = "x86_64-pc-windows-msvc"
    obj = assemble(triple, b".text\n.globl entry\nentry: ret\n")
    names = (b"root_\xff", b"root_\xfe", b"root_\xef\xbf\xbd", b"root_x", b"root_7", b"root_*", b"root_[", b"root_")
    tags = tuple(f"loaded-member-{i}!".encode() for i in range(len(names)))
    with tempfile.TemporaryDirectory() as tmp:
        members = []
        for i, (name, tag) in enumerate(zip(names, tags, strict=True)):
            member = f"member{i}.obj"
            code = b'.text\n.globl "' + name + b'"\n"' + name + b'": ret\n.ascii "' + tag + b'"\n'
            (Path(tmp) / member).write_bytes(assemble(triple, code))
            members.append(member)
        subprocess.run(["llvm-ar", "rcsD", "roots.lib", *members], cwd=tmp, check=True)
        archive = (Path(tmp) / "roots.lib").read_bytes()
        if any(name + b"\x00" not in archive for name in names):
            raise ValueError("missing raw archive name")
    base = ["-flavor", "link", "--no-fork", "/machine:x64", "/nodefaultlib", "/timestamp:0", "/verbose",
            "/out:main.exe", "/entry:entry", "/subsystem:console", "entry.obj", "roots.lib"]
    inputs = {"entry.obj": obj, "roots.lib": archive}
    for key, flags, expected in [
        ("none", [], []),
        ("prefix", ["/includeglob:root_*"], list(range(len(names)))),
        ("byte", ["/includeglob:root_?"], [0, 1, 3, 4, 5, 6]),
        ("three", ["/includeglob:root_???"], [2]),
        ("exact", ["/includeglob:root_\ufffd"], [2]),
        ("literal", [r"/includeglob:root_\*"], [5]),
        ("range", ["/includeglob:root_[0-9]"], [4]),
        ("negated", ["/includeglob:root_[!0-9]"], [0, 1, 3, 5, 6]),
        ("bracket", ["/includeglob:root_["], [6]),
        ("optional", ["/includeoptional:root_\ufffd", "/includeoptional:absent"], [2]),
        ("overlap", ["/includeoptional:root_x", "/includeglob:root_[a-z]", "/includeglob:root_?"], [0, 1, 3, 4, 5, 6]),
        ("missing", ["/include:absent"], None),
    ]:
        files = check(programs, folder, f"coff/roots/{key}", [*base, *flags], inputs, expected is not None)
        if files is not None:
            image = files["main.exe"]
            counts = [image.count(marker) for marker in tags]
            if counts != [int(i in expected) for i in range(len(names))]:
                raise ValueError(f"unexpected archive members for {key}: {counts}")


def long_names(image):
    """Read the references as well as the bytes, including names starting inside other names."""
    pe, = struct.unpack_from("<I", image, 0x3c)
    if image[pe:pe + 4] != b"PE\0\0":
        raise ValueError("expected PE image")
    sections, records, count, extra = struct.unpack_from("<H4xIIH", image, pe + 6)
    first = records + 18 * count
    size, = struct.unpack_from("<I", image, first)
    strings = image[first:first + size]
    if not records or size < 4 or len(strings) != size:
        raise ValueError("missing COFF string table")

    def read(offset):
        if not 4 <= offset < size:
            raise ValueError("invalid COFF name offset")
        return strings[offset:strings.index(b"\0", offset)]

    headers = {}
    for index in range(sections):
        start = pe + 24 + extra + 40 * index
        field = image[start:start + 8].rstrip(b"\0")
        if field.startswith(b"/"):
            offset = int(field[1:])
            headers[read(offset)] = offset
    symbols = {}
    index = 0
    while index < count:
        start = records + 18 * index
        prefix, offset = struct.unpack_from("<II", image, start)
        if not prefix:
            symbols[read(offset)] = offset
        index += 1 + image[start + 17]
    if index != count:
        raise ValueError("invalid auxiliary record count")
    return headers, symbols


def coff_suffixes(programs, folder):
    # Section header offsets and symbol offsets are rewritten separately
    # by the PE writer. Exercise both with one string table.
    section = b".debug_bytes_long"
    names = [b"front" + section, b"middle_shared_tail", b"shared_tail", b"front_binary_\xff_tail",
             b"binary_\xff_tail", b"binary_\xfe_tail", b"binary_\xef\xbf\xbd_tail"]
    for machine, triple in [("x64", "x86_64"), ("arm64", "aarch64")]:
        for debug in ("dwarf", "symtab"):
            for order in ("forward", "reverse"):
                source = bytearray(b".text\n.globl entry\nentry: ret\n")
                for name in names if order == "forward" else reversed(names):
                    source.extend(b'.globl "' + name + b'"\n"' + name + b'": ret\n')
                if debug == "dwarf":
                    source.extend(b'.section ' + section + b',"dr"\n.byte 2\n')
                obj = assemble(triple + "-pc-windows-msvc", source)
                files = check(programs, folder, f"coff/{machine}/suffix/{debug}/{order}",
                              ["-flavor", "link", "--no-fork", f"/machine:{machine}", "/nodefaultlib",
                               "/timestamp:0", "/entry:entry", "/subsystem:console", "/out:main.exe",
                               f"/debug:{debug}", "input.obj"], {"input.obj": obj}, True)
                headers, symbols = long_names(files["main.exe"])
                if (not set(names) <= symbols.keys()
                        or symbols[names[2]] != symbols[names[1]] + len(b"middle_")
                        or symbols[names[4]] != symbols[names[3]] + len(b"front_")
                        or debug == "dwarf" and headers.get(section) != symbols[names[0]] + len(b"front")):
                    raise ValueError(f"unexpected COFF name offsets {headers!r} {symbols!r}")


def arm64ec(programs, folder):
    # Use the existing PE suite's load configuration record. The object
    # with exported functions exercises the actual ARM64EC thunk table.
    from verified import ROOT
    coff = ROOT.parents[2] / "crates/bald/tests/pe_upstream/lld/fixtures/lld/test/COFF"
    triple = "arm64ec-windows"
    config = assemble(triple, (coff / "Inputs/loadconfig-arm64ec.s").read_bytes())
    obj = assemble(triple, b".text\n.globl target\n.p2align 2\ntarget: mov w0, #7\nret\n")
    for name, export, ok in [("direct", "target", True), ("named", "alias=target", True),
                             ("ordinal", "target,@17", True), ("unknown", "other", False)]:
        files = check(programs, folder, f"arm64ec/{name}",
                      ["-flavor", "link", "--no-fork", "/machine:arm64ec", "/dll", "/nodefaultlib", "/noentry",
                       "/timestamp:0", "/out:ec.dll", "/implib:ec.lib", f"/export:{export}", "func.obj", "config.obj"],
                      {"func.obj": obj, "config.obj": config}, ok)
        if files is not None:
            exports = subprocess.run(["llvm-readobj", "--coff-exports", "-"], input=files["ec.dll"],
                                     stdout=subprocess.PIPE, check=True).stdout
            if b"Name: " + export.split("=")[0].split(",")[0].encode() not in exports:
                raise ValueError(f"missing ARM64EC export: {exports!r}")


def macho(programs, folder):
    # The byte names are distinct even when their UTF-8 replacement
    # spellings coincide. Check public symbols without decoding them.
    names = (b"_alpha", b"_beta", b"_raw\xff", b"_raw\xfe", b"_trim\xc2\xa0", b"_trim")
    source = bytearray(b".subsections_via_symbols\n.text\n")
    for public in names:
        source += b'.globl "' + public + b'"\n"' + public + b'": ret\n'
    for arch in ("x86_64", "arm64"):
        obj = assemble(arch + "-apple-macos11", source)
        base = ["-flavor", "darwin", "--no-fork", "-arch", arch, "-platform_version", "macos", "11", "11",
                "-dylib", "input.o", "-o", "sample.dylib", "-dependency_info", "ledger"]
        for key, contents, selected in [
            ("exact", b"_raw\xff\n", {names[2]}),
            ("both", b"_raw*\n", {names[2], names[3]}),
            ("space", b"_trim\xc2\xa0 \t# comment\r\n", {names[4]}),
            ("trim", b"\t_trim\x0b\r\n", {names[5]}),
            ("pattern", b"_alph?\n", {names[0]}),
            ("malformed", b"_raw[z-a]\n", None),
        ]:
            for option in ("exported", "unexported"):
                args = [*base, f"-{option}_symbols_list", "names"]
                files = check(programs, folder, f"macho/{arch}/{option}/{key}", args,
                              {"input.o": obj, "names": contents}, selected is not None)
                if files is None:
                    continue
                if b"input.o\0" not in files["ledger"] or b"sample.dylib\0" not in files["ledger"]:
                    raise ValueError("missing Mach-O dependency records")
                if selected is not None:
                    public = subprocess.run(["llvm-nm", "--extern-only", "--defined-only", "--just-symbol-name", "-"],
                                            input=files["sample.dylib"], stdout=subprocess.PIPE, check=True).stdout
                    wanted = selected if option == "exported" else set(names) - selected
                    if set(public.splitlines()).intersection(names) != wanted:
                        raise ValueError(f"unexpected Mach-O names for {option}/{key}: {public!r}")
        order = b"arm64:input.o:_raw\xff\nx86_64:input.o:_raw\xfe\n_alpha\n"
        files = check(programs, folder, f"macho/{arch}/order", [*base, "-order_file", "order"],
                      {"input.o": obj, "order": order}, True)
        ordered = subprocess.run(["llvm-nm", "-n", "--extern-only", "--defined-only", "--just-symbol-name", "-"],
                                 input=files["sample.dylib"], stdout=subprocess.PIPE, check=True).stdout
        first = names[2 if arch == "arm64" else 3]
        if [line for line in ordered.splitlines() if line in names] != [first, *(n for n in names if n != first)]:
            raise ValueError(f"unexpected {arch} order {ordered!r}")


def compare(original, projected):
    programs = (original.resolve(strict=True), projected.resolve(strict=True))
    if programs[0].samefile(programs[1]):
        raise ValueError("expected two independent release builds")
    before = [executable_hash(p) for p in programs]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp) / "link"
        elf(programs, work)
        coff(programs, work)
        macho(programs, work)
    if before != [executable_hash(p) for p in programs]:
        raise ValueError("linker changed during comparisons")
