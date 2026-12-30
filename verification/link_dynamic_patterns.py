"""Versioned export sets under GNU and LLVM glob syntax."""

import argparse
from contextlib import chdir
from pathlib import Path
import tempfile

from link_dynamic_script import exports
from link_reference_tools import assemble, compare_file, require, run


NAMES = [
    "anchor", "answer", "a1swer", "abacus", "answerX", "other", "aQswer", "a_swer",
    "a-swer", "api_01", "api_aa", "a*", "a?", "a[bc]", "a]swer", "a!swer",
    "[a-", "[[-", "[^[-", "x[[-", "[[.a", r"\\", r"a\\",
    "asr", "aaasr", "asrr", "as", "asm", "asrsr", "first", "a", "aba", "abab", "ababa",
]
PATTERNS = [
    "a*s*r", "a[nb]swer", "a[n-z]swer", "a[!n]swer", "a[^n]swer", "a[]n]swer",
    "a[n-]swer", "a[!]swer", "a[[]bc]", '"a*"', '"a?"', '"a[bc]"', "a[*]",
    r"a\*", "a***", "**", 'extern "C" { a*s*r; }', "a[!0-9]s*r", "a**?**r", "*b*a*b*",
    "*ab*ab*", "a*a*a", "api_[0-9][0-9]", "a[n*]*", "*s*r*", "a[!]]swer", "a[*?]",
]


def scripts(flavor):
    for pat in PATTERNS:
        yield "V { global: anchor; "+pat+"; local: *; };"
    yield "V { global: anchor; a*s*r; local: *; }; W { global: a[nb]swer; };"
    yield "V { global: anchor; answer; local: *; }; W { global: a*s*r; };"
    yield 'V { global: extern "C" { anchor; a[0-9Q]*; }; local: *; };'
    yield 'V { global: anchor; a*[!0-9]r; local: api_[a-z]*; }; W { global: *; };'
    if flavor == "ld.bfd":
        for pat in ["a[z-a]swer", "a[b-an]swer", "a[", "a[[.n.]]swer", r"a\nswer", "[a-", "[[-", "[^[-", "*[[-", "*[a-",
                    "[[.a", "a[n[.sw.]]swer", "a[s[.sw.]n]swer", "a[!s[.sw.]]swer", "a[a-[.sw.]n]swer"]:
            yield "V { global: anchor; "+pat+"; local: *; };"
        # A pattern whose wildcards are all escaped is a name, and comes before every wildcard.
        yield r"V { global: anchor; a*r; local: *; }; W { global: a\nswer; };"
        yield r"V { global: anchor; a\nswer; local: *; }; W { global: a*r; };"


def compare(ref, bald, flavor):
    tools = [[flavor], [ref, "--flavor", flavor]]
    if bald:
        tools.append([bald, "--flavor", flavor])
    for i, script in enumerate(scripts(flavor)):
        Path("map").write_text(script+"\n")
        args = ["-shared", "-soname", "test.so", "--version-script", "map", "names.o"]
        for k, cmd in enumerate(tools):
            output = f"{flavor}-{i}-{k}.so"
            run(*cmd, "-o", output, *args)
            if k == 1:
                compare_file(ref, output, "--flavor", flavor, *args)
            found = exports(output)
            if k == 0:
                expected = found
            else:
                require(expected == found, (cmd, script, expected ^ found, found))
    return i+1


def invalid(ref):
    for pattern, error in [("a[nb", "invalid version pattern class"),
                           ("a[z-a]swer", "invalid version pattern class"),
                           ('"a*', "unterminated quoted version pattern"),
                           ('extern "Bad" { f; }', "unsupported version script language")]:
        Path("map").write_text("V { global: "+pattern+"; };")
        run(ref, "--flavor", "ld.lld", "-o", "bad", "-shared", "-soname", "bad.so",
            "--version-script", "map", "names.o", failure=error)
        require(not Path("bad").exists(), "published malformed version script")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    options = parser.parse_args()
    ref = options.reference.resolve()
    bald = options.bald.resolve() if options.bald else None
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        assemble("names", ".data\n"+"".join(
            f'.globl "{n}"\n.type "{n}",@object\n"{n}": .long {i}\n.size "{n}",4\n'
            for i, n in enumerate(NAMES)))
        total = sum(compare(ref, bald, flavor) for flavor in ["ld.bfd", "ld.lld"])
        invalid(ref)
    print(f"Compared {total} version maps across {len(NAMES)} literal and wildcard spellings")


if __name__ == "__main__":
    main()
