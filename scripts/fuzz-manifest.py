#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Mutation fuzzer for `/MANIFESTINPUT`: the XML manifests an lld-link-style
link merges into the one it embeds (bald-pe-manifest-merge).

Seeds are real-world shapes (prefixed namespaces, comments, a BOM, repeated
elements to merge, compatibility lists). Mutations insert XML tokens and
entities, cut and repeat text, and nest elements thousands deep, which
reached a recursion with no bound (a stack overflow at about 13,000 levels
on Linux, 1,600 on Windows' 1 MiB main stack). Flags crashes, panics and
hangs. A document the merger refuses is an ordinary error.

Usage:  uv run --script scripts/fuzz-manifest.py [seconds] [random-seed] [--bald PATH]
"""

import os, random, shutil, subprocess, sys, tempfile, time

from fuzz_support import bald_binary, check_seeds, finish_mutations, mutation_settings, run_mutation
from script_support import nothing_checked

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BALD = bald_binary(sys.argv, os.path.join(ROOT, "target", "release", "bald" + (".exe" if os.name == "nt" else "")))
WORK = tempfile.mkdtemp(prefix="bald-fuzz-manifest-")

ASM = 'xmlns="urn:schemas-microsoft-com:asm.v1" manifestVersion="1.0"'
TRUST = ('<trustInfo xmlns="urn:schemas-microsoft-com:asm.v3"><security><requestedPrivileges>'
         '<requestedExecutionLevel level="asInvoker" uiAccess="false"/></requestedPrivileges></security></trustInfo>')
SEEDS = [
    f'<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n<assembly {ASM}>{TRUST}</assembly>\n',
    # ripgrep's: prefixed applications to merge, comments.
    f'<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n<!-- c -->\n<assembly {ASM} '
    'xmlns:asmv3="urn:schemas-microsoft-com:asm.v3">\n<asmv3:application>\n<asmv3:windowsSettings '
    'xmlns="http://schemas.microsoft.com/SMI/2019/WindowsSettings"><activeCodePage>UTF-8</activeCodePage>'
    '</asmv3:windowsSettings>\n</asmv3:application>\n<!-- d -->\n<asmv3:application><asmv3:windowsSettings '
    'xmlns:ws2="http://schemas.microsoft.com/SMI/2016/WindowsSettings"><ws2:longPathAware>true</ws2:longPathAware>'
    '</asmv3:windowsSettings></asmv3:application>\n</assembly>\n',
    # uv's: a BOM, an identity, compatibility, an equal trustInfo.
    f'\ufeff<?xml version="1.0" encoding="UTF-8" standalone="yes"?>\n<assembly {ASM}>'
    '<assemblyIdentity name="app" type="win32" version="1.2.3.4"></assemblyIdentity>'
    '<compatibility xmlns="urn:schemas-microsoft-com:compatibility.v1"><application>'
    '<supportedOS Id="{a}"></supportedOS><supportedOS Id="{b}"/></application></compatibility>'
    f'{TRUST}</assembly>',
    f"<assembly {ASM}><dependency><dependentAssembly><assemblyIdentity type='win32' "
    "name='Microsoft.Windows.Common-Controls' version='6.0.0.0' processorArchitecture='*' "
    "publicKeyToken='6595b64144ccf1df' language='*'/></dependentAssembly></dependency>"
    "<file name='a&amp;b.dll'>&lt;text&gt; &#x41;&#66;</file></assembly>",
]
TOKENS = ["<a>", "</a>", "<a/>", "<", ">", "/>", "</", "=", '"', "'", " ", "\n", "xmlns", "xmlns:p=\"u\"",
          "p:", ":", "<!--", "-->", "<?xml", "?>", "<!DOCTYPE", "<![CDATA[", "]]>", "&amp;", "&lt;",
          "&#x41;", "&#", "&", ";", "\ufeff", "assembly", "application", "windowsSettings",
          "requestedExecutionLevel", "level=\"x\"", "encoding=\"UTF-16\"", "\x00", "\udcff"]


SNIPPETS = [TRUST, "<a/>", "<a b=\"c\">t</a>", "<!-- n -->", "<p:a xmlns:p=\"u\"><p:b/></p:a>",
            "<application xmlns=\"urn:schemas-microsoft-com:asm.v3\"><windowsSettings/></application>",
            "<compatibility xmlns=\"urn:schemas-microsoft-com:compatibility.v1\"><application>"
            "<supportedOS Id=\"{c}\"/></application></compatibility>",
            "<assemblyIdentity name=\"x\" version=\"1.0.0.0\" type=\"win32\"/>"]


def boundary(text):
    """A position just after a tag, where an element may start."""
    ends = [i + 1 for i, c in enumerate(text) if c == ">"]
    return random.choice(ends[:-1] or ends or [0])


def nest(text):
    """Nest elements from a few to 100,000 deep after a tag."""
    depth = int(10 ** random.uniform(0, 5))
    at = boundary(text)
    name = random.choice(["a", "p:a", "application"])
    return text[:at] + f"<{name}>" * depth + f"</{name}>" * depth + text[at:]


def mutate(seed):
    """Mostly well-formed edits at tag boundaries, which reach the merge;
    the rest break the document for the parser."""
    text = seed
    for _ in range(random.randint(1, 2)):
        r = random.random()
        at = random.randrange(len(text) + 1)
        if r < 0.2:
            text = nest(text)
        elif r < 0.5:
            at = boundary(text)
            text = text[:at] + random.choice(SNIPPETS) * random.choice([1, 1, 2, 50]) + text[at:]
        elif r < 0.7:
            text = text[:at] + random.choice(TOKENS) + text[at:]
        elif r < 0.8:
            text = text[:at] + text[random.randrange(at, len(text) + 1):]
        elif r < 0.9:
            text = text[:at] + random.choice(TOKENS) * random.randint(10, 20000) + text[at:]
        else:
            start = random.randrange(len(text))
            text = text[:at] + text[start:start + random.randint(1, 400)] + text[at:]
    return text.encode("utf-8", "surrogatepass")


def main():
    budget = mutation_settings(BALD, sys.argv)
    source, obj = os.path.join(WORK, "m.c"), os.path.join(WORK, "m.obj")
    with open(source, "w") as f:
        f.write("int main(void) { return 0; }\n")
    if shutil.which("clang") is None or subprocess.run(
            ["clang", "--target=x86_64-pc-windows-msvc", "-c", source, "-o", obj], capture_output=True).returncode:
        nothing_checked("clang cannot emit COFF here — manifests NOT fuzzed")
    out = os.path.join(WORK, "m.exe")
    mode = ["-flavor", "lld-link", "--no-fork", obj, "/entry:main", "/nodefaultlib", "/manifest:embed",
            "/manifestinput:@IN@", f"/out:{out}"]
    seeds = {f"seed{i}.manifest": seed.encode() for i, seed in enumerate(SEEDS)}
    # `check_seeds` puts its own `-o` first, which `-flavor` must precede.
    failures = []
    for name, data in seeds.items():
        path = os.path.join(WORK, name)
        with open(path, "wb") as f:
            f.write(data)
        result = subprocess.run([BALD, *(arg.replace("@IN@", path) for arg in mode)], capture_output=True)
        if result.returncode:
            failures.append(f"{name}: {result.stderr.decode(errors='replace').strip()[:160]}")
    print(f"seeds: {len(seeds) - len(failures)} of {len(seeds)} manifests merge unmutated")
    if failures:
        print("harness error: fix the seeds\n  " + "\n  ".join(failures))
        sys.exit(2)
    deadline = time.monotonic() + budget
    cases = linked = 0
    seen = {}
    while time.monotonic() < deadline:
        data = mutate(random.choice(SEEDS))
        linked += bool(run_mutation(WORK, seen, [BALD, *mode], data, suffix=".manifest", cwd=WORK))
        cases += 1
    sys.exit(finish_mutations(cases, seen, WORK, linked=linked))


if __name__ == "__main__":
    main()
