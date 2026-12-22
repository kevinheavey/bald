"""Static .symver aliases and archive extraction without dynamic metadata."""

from itertools import permutations
from pathlib import Path
import subprocess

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
    flavors(ref, producers)
    archive_flavors(ref, producers)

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


# Spelling, binding and strength of each competing definition.
DEFINITIONS = {
    "plain": ("", ".globl"), "plain-weak": ("", ".weak"),
    "default": ("@@FOO_2", ".globl"), "default-weak": ("@@FOO_2", ".weak"),
    "exact": ("@FOO_2", ".globl"), "exact-weak": ("@FOO_2", ".weak"),
}


def competitor(kind, code):
    version, binding = DEFINITIONS[kind]
    name = f"choice{code}" if version else "answer"
    alias = f".symver {name},answer{version}" if version else ""
    return assemble(f"{kind}-{code}", f"""
        {binding} {name}
        .type {name},@function
        # A local label locates this body when its definition loses.
        body{code}:
        {name}: mov ${code},%eax
            ret
        .size {name},.-{name}
        {alias}
    """)


def outcome(tool, flags, path, args):
    """The exit status of the linked program, or None if the link fails."""
    path.unlink(missing_ok=True)
    p = subprocess.run([tool, *flags, "-o", path, *args], capture_output=True, text=True, timeout=60)
    if p.returncode:
        require(p.returncode > 0, (tool, args, p.stderr))
        return None
    return subprocess.run([path.absolute()], timeout=5).returncode


def flavors(ref, producers):
    """Every ordered pair and a set of triples, compared with each linker."""
    callers = [caller("flavor-plain", ""), caller("flavor-exact", "FOO_2")]
    files = {(kind, i): competitor(kind, 20+i) for kind in DEFINITIONS for i in range(3)}
    cases = [(a, b) for a in DEFINITIONS for b in DEFINITIONS]
    # A weak default folds into an earlier strong FOO_2, but only as the
    # first default. The other triples interleave all three spellings.
    cases += list(permutations(("plain-weak", "default-weak", "exact-weak")))
    cases += list(permutations(("plain", "default-weak", "exact")))
    cases += list(permutations(("plain-weak", "default-weak", "exact")))
    cases += [("exact-weak", "default-weak", "default-weak"), ("default-weak", "exact", "default-weak")]
    mine, theirs = Path("flavor-lean"), Path("flavor-external")
    linked = split = 0
    for request in callers:
        for case in cases:
            args = [request, *(files[kind, i] for i, kind in enumerate(case))]
            results = []
            for tool in producers:
                gnu = tool == "ld.bfd"
                flavor = ["--flavor", "ld.bfd" if gnu else "ld.lld"]
                expected = outcome(tool, ["-static"] if gnu else ["--no-incremental", "-static"], theirs, args)
                actual = outcome(ref, [], mine, [*flavor, *args])
                # Bald's LLD mode also accepts an explicit version that
                # only a default provides. LLD leaves it undefined.
                exact = any(kind.startswith("exact") for kind in case)
                if not gnu and request == callers[1] and not exact:
                    require(actual is None, (flavor, args, actual))
                    continue
                require(actual == expected, (flavor, args, expected, actual))
                results.append(actual)
                if actual is not None:
                    linked += 1
                    run(ref, "--check", mine, *flavor, *args)
                    run(ref, "--audit", theirs, *flavor, *args)
            # Without a flavor, never pick a side when the linkers differ.
            neutral = outcome(ref, [], mine, args)
            require(neutral is None or set(results) == {neutral}, (args, results, neutral))
            if len(results) == len(producers) and len(set(results)) == 1:
                require(neutral == results[0], (args, results, neutral))
            if len(set(results)) > 1:
                split += 1
    require(linked > 100 and split > 0, (linked, split))
    strong, weak = files["plain", 0], files["default-weak", 1]
    run(ref, "-o", "bad", callers[1], strong, weak, failure="use --flavor")
    args = ["--gc-sections", callers[1], strong, weak]
    require(outcome("ld.bfd", ["-static"], theirs, args) == 21, "GNU ld strong plain definition")
    run(ref, "--audit-stripped", without_sections(theirs.read_bytes()), "--flavor", "ld.bfd", *args)
    # The same pair is unambiguous when nobody asks for the version.
    require(outcome(ref, [], mine, [callers[0], strong, weak]) == 20, "plain reference")
    run(ref, "-o", "bad", "--flavor", "gold", callers[0], strong, failure="usage")
    # GNU ld has more rules for tentative definitions and for several
    # spellings in one object.
    common = assemble("flavor-common", ".comm answer,4,4")
    both = assemble("flavor-both", """
        .weak answer,inner
        answer: mov $1,%eax; ret
        inner: mov $2,%eax; ret
        .symver inner,answer@@FOO_2
    """)
    for args in ([callers[0], common, weak], [callers[0], both]):
        for flags in ([], ["--flavor=ld.bfd"]):
            run(ref, "-o", "bad", *flags, *args, failure="unsupported mixture of versioned definitions")
    print(f"GNU ld and LLD version rules: {linked} matching links, {split} conflicts")


def archive_flavors(ref, producers):
    """An explicit request extracts a default for GNU ld alone."""
    exact = caller("flavor-lazy", "FOO_2")
    strong, weak = competitor("plain", 30), competitor("default-weak", 31)
    run("ar", "rcs", "flavor-weak.a", weak)
    args = [exact, strong, "flavor-weak.a"]
    path = Path("flavor-archive")
    for flavor, expected in (("ld.bfd", 31), ("ld.lld", None)):
        require(outcome(ref, [], path, ["--flavor", flavor, *args]) == expected, flavor)
    if "ld.bfd" in producers:
        require(outcome("ld.bfd", ["-static"], path, args) == 31, "GNU ld archive member")
        run(ref, "--audit", path, "--flavor", "ld.bfd", *args)
    run(ref, "-o", "bad", *args, failure="use --flavor")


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
