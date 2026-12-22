"""Static .symver aliases and archive extraction without dynamic metadata."""

from pathlib import Path

from link_reference_phdr import without_sections
from link_reference_static import images, symbol_position
from link_reference_tools import assemble, at, execute, require, run, symbols


def caller(name, version):
    return assemble(name, f"""
        {'.symver answer,answer@'+version if version else ''}
        .global _start
        _start:
            call answer
            mov %eax,%edi
            mov $60,%eax
            syscall
    """)


def provider(name, version, code):
    return assemble(name, f"""
        .global {name}
        .type {name},@function
        {name}: mov ${code},%eax
            ret
        .size {name},.-{name}
        .symver {name},answer{version}
    """)


def check_versions(ref, producers):
    current = provider("implementation", "@@FOO_2", 42)
    old = provider("previous", "@FOO_1", 17)
    plain = caller("ask", "")
    exact = caller("ask2", "FOO_2")
    prior = caller("ask1", "FOO_1")
    unknown = caller("ask3", "FOO_3")
    run("ar", "rcs", "versions.a", old, current)
    run("ar", "rcsT", "versions-thin.a", current, old)
    # The index is still checked against the complete, unedited spelling.
    data = bytearray(Path("versions.a").read_bytes())
    pos = data.index(b"answer@@FOO_2\0")
    data[pos+12] = ord("8")
    Path("stale.a").write_bytes(data)
    run(ref, "-o", "bad", plain, "stale.a", failure="index mismatch")
    for case, args, code, selected in [
        ("direct", [plain, current], 42, "implementation"),
        ("default", [plain, "versions.a"], 42, "implementation"),
        ("thin", [plain, "versions-thin.a"], 42, "implementation"),
        ("previous", [prior, "versions.a"], 17, "previous"),
        ("mixed", ["--start-group", "versions.a", plain, "--end-group"], 42, "implementation"),
    ]:
        inputs = ["--gc-sections", *args]
        for tool, path in images(ref, producers, "version-"+case, inputs, code):
            names = symbols(path)
            require(names[selected][0] > 0, (path, names))
            if tool == ref:
                key = "answer@@FOO_2" if code == 42 else "answer@FOO_1"
                require(names[key][0] == names[selected][0], names)
            raw = bytearray(path.read_bytes())
            run(ref, "--audit-stripped", without_sections(raw), *inputs)
            # Change the call without changing the exported version or target body.
            raw[at(raw, names["_start"][0])+1] ^= 1
            Path("changed-call").write_bytes(raw)
            run(ref, "--audit", "changed-call", *inputs, failure="uncaught exception")
            run(ref, "--audit-stripped", without_sections(raw), *inputs, failure="uncaught exception")

    version_pair(ref, producers)
    qualified_group(ref, producers)

    # GNU ld searches the default under its explicit version as well.
    # LLD can reject that request even when the provider is a regular input.
    gnu = [tool for tool in producers if tool == "ld.bfd"]
    for case, source in (("object", current), ("library", "versions.a")):
        args = [exact, source]
        for _, path in images(ref, gnu, "version-exact-"+case, args, 42):
            data = path.read_bytes()
            run(ref, "--audit-stripped", without_sections(data), *args)
            wrong = data.replace(b"answer@@FOO_2\0", b"answer@@FOO_3\0")
            require(wrong != data, path)
            Path("false-version").write_bytes(wrong)
            run(ref, "--audit", "false-version", *args, failure="ambiguous or missing")
    for args in ([plain, old], [unknown, "versions.a"],
                 ["--start-group", "versions.a", "--end-group", plain]):
        run(ref, "-o", "bad", *args, failure="unresolved symbol")

    own = assemble("own", ".globl answer\nanswer: mov $9,%eax; ret")
    for _, path in images(ref, producers, "version-shadow", [plain, own, "versions.a"], 9):
        require("implementation" not in symbols(path), "default pulled despite a definition")
    run(ref, "-o", "bad", plain, own, current, failure="duplicate definition")
    other = provider("other", "@@FOO_3", 1)
    run(ref, "-o", "bad", plain, other, current, failure="conflicting default versions")
    print("Static default and explicit versions, archive spellings and unselected providers passed")


def version_pair(ref, producers):
    both = assemble("both-versions", """
        .symver previous_call,answer@FOO_1
        .globl _start
        _start:
            call previous_call
            mov %eax,%r12d
            call answer
            add %r12d,%eax
            mov %eax,%edi
            mov $60,%eax
            syscall
    """)
    args = [both, "versions.a"]
    for tool, path in images(ref, producers, "two-versions", args, 59):
        run(ref, "--audit-stripped", without_sections(path.read_bytes()), *args)
        if tool != ref:
            continue
        # LLD can publish *both* functions under one bare spelling.
        # Keep each row, then try to pass one address off as both.
        data = bytearray(path.read_bytes())
        rows = [symbol_position(data, s) for s in ("answer@@FOO_2", "answer@FOO_1")]
        data = data.replace(b"answer@@FOO_2\0", b"answer\0"+bytes(7))
        data = data.replace(b"answer@FOO_1\0", b"answer\0"+bytes(6))
        copy = Path("bare-versions")
        copy.write_bytes(data)
        run(ref, "--audit", copy, *args)
        x, y = rows
        data[x+8:x+16] = data[y+8:y+16]
        copy.write_bytes(data)
        run(ref, "--audit", copy, *args, failure="static symbol version")


def qualified_group(ref, producers):
    script = Path("version-origin.ld")
    script.write_text("""
        GROUP(versions.a ask.o)
        SECTIONS {
            .text 0x401000 : {
                ask.o(.text)
                versions.a:implementation.o(.text)
                *(.text*)
            }
        }
    """)
    for _, path in images(ref, producers, "version-origin", ["-T", script], 42):
        names = symbols(path)
        require(names["_start"][0] < names["implementation"][0], names)

    entry = assemble("entry-version", """
        .globl go
        go: mov $42,%edi; mov $60,%eax; syscall
        .symver go,begin@@FOO_1
    """)
    run("ar", "rcs", "entry-version.a", entry)
    run(ref, "-o", "versioned-entry", "-e", "begin", "entry-version.a")
    execute(Path("versioned-entry"), 42)
    run(ref, "--check", "versioned-entry", "-e", "begin", "entry-version.a")
