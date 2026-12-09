"""Compare loader-visible ELF flags and ignored -z diagnostics in GNU and LLD links."""
import argparse
from itertools import product
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from elf_facts import Elf
from reference_lld import reference_lld
from static_elf_verification import assemble


FLAGS, FLAGS1, GNU_FLAGS1, BIND_NOW, SYMBOLIC = 30, 0x6ffffffb, 0x6ffffdf4, 24, 16
MODERN = {"global": 2, "nodelete": 8, "loadfltr": 0x10, "initfirst": 0x20, "nodlopen": 0x40,
          "origin": 0x80, "interpose": 0x400, "nodefaultlib": 0x800, "nodump": 0x1000, "globalaudit": 0x1000000}
GNU_ONLY = {"loadfltr", "nodump", "globalaudit", "unique", "nounique"}
WORDS = (*MODERN, "now", "lazy", "unique", "nounique")


def fixtures(work):
    stack = '\n.section .note.GNU-stack,"",@progbits\n'
    root = '.text\n.globl _start\n_start: call external@PLT\n'
    for name, code in [("root", root + "ret"), ("tls", root + "mov tlsvar@gottpoff(%rip),%rax\nret"),
                       ("provider", ".text\n.globl external\nexternal: ret\n.section .tdata,\"awT\",@progbits\n"
                                    ".globl tlsvar\n.type tlsvar,@tls_object\ntlsvar: .long 1")]:
        (work / (name + ".o")).write_bytes(assemble(work, code + stack))
    subprocess.run([reference_lld("ld.lld"), "-shared", "provider.o", "-o", "provider.so"], cwd=work, check=True)


def tags(elf, selected):
    dynamic, = [s for s in elf.segments if s["type"] == 2]
    result = []
    for tag, value in struct.iter_unpack("<QQ", elf.data[dynamic["offset"]:dynamic["offset"] + dynamic["filesz"]]):
        if tag == 0:
            return sorted(result)
        if tag in selected:
            result.append((tag, value))
    raise ValueError("unterminated PT_DYNAMIC")


def expected(lld, kind, tls, legacy, symbolic, words):
    # LLD ignores GNU-only keywords. All other keywords in this matrix are shared.
    active = [w for w in words if not lld or w not in GNU_ONLY]
    now = next((w == "now" for w in reversed(active) if w in ("now", "lazy")), False)
    unique = next((w == "unique" for w in reversed(active) if w in ("unique", "nounique")), False)
    symbolic = symbolic and (lld or kind == "so")
    old = int("origin" in active) | (2 * symbolic) | (8 * now) | (16 if tls and kind == "so" else 0)
    modern = int(now) | (0x08000000 if kind == "pie" else 0)
    for word in active:
        modern |= MODERN.get(word, 0)
    if not lld and kind != "so":
        modern &= ~0x68
    tags = []
    if old:
        if legacy and not lld and not old & 16:
            if now:
                tags.append((BIND_NOW, 0))
        else:
            tags.append((FLAGS, old))
    if modern:
        tags.append((FLAGS1, modern))
    if unique:
        tags.append((GNU_FLAGS1, 1))
    if symbolic and not lld:
        tags.append((SYMBOLIC, 0))
    return sorted(tags)


def cases():
    for history in [(), *((w,) for w in WORDS), *product(WORDS, repeat=2)]:
        yield "so", False, False, False, history
    # Cross output kind with initial-exec TLS, legacy tag encoding and symbolic binding.
    for kind, tls, legacy, symbolic in product(("so", "pie", "exe"), (False, True), (False, True), (False, True)):
        for history in [(), ("origin", "now"), ("now", "origin", "lazy"),
                        ("initfirst", "nodelete", "nodlopen", "nodefaultlib"), WORDS]:
            yield kind, tls, legacy, symbolic, history


def check(command, work, lld, case, joined, input_name=None):
    kind, tls, legacy, symbolic, words = case
    flags = {"so": ["-shared"], "pie": ["-pie"], "exe": []}[kind]
    flags.append("--disable-new-dtags" if legacy else "--enable-new-dtags")
    if symbolic:
        flags.append("-Bsymbolic")
    flags += ["-z" + w for w in words] if joined else [arg for w in words for arg in ("-z", w)]
    image = work / "image"
    image.unlink(missing_ok=True)
    run = subprocess.run([*command, *flags, "-o", "image", input_name or ("tls.o" if tls else "root.o"), "provider.so"],
                         cwd=work, capture_output=True, text=True, timeout=20)
    if run.returncode:
        raise ValueError((command, case, run.returncode, run.stderr))
    elf = Elf(image.read_bytes())
    if (elf.is64, elf.machine, elf.type) != (True, 62, 2 if kind == "exe" else 3):
        raise ValueError("unexpected ELF image kind")
    actual = tags(elf, (FLAGS, FLAGS1, GNU_FLAGS1, BIND_NOW, SYMBOLIC))
    want = expected(lld, *case)
    warnings = [line.split("unknown -z value: ", 1)[-1] for line in run.stderr.splitlines()]
    ignored = [word for word in words if lld and word in GNU_ONLY]
    if actual != want or warnings != ignored:
        raise ValueError((command, case, actual, want, warnings, ignored))


def partial_links(command, work, lld):
    count = 0
    for tls, words in product((False, True), [("origin", "now"), ("nodelete", "initfirst", "nodlopen")]):
        partial = work / "partial.o"
        partial.unlink(missing_ok=True)
        subprocess.run([*command, "-r", *("-z" + w for w in words), "tls.o" if tls else "root.o",
                        "-o", "partial.o"], cwd=work, check=True, capture_output=True)
        elf = Elf(partial.read_bytes())
        if (elf.type, elf.machine) != (1, 62) or any(s["type"] == 6 for s in elf.sections):
            raise ValueError((command, words, "partial link carried a dynamic table"))
        count += 1
        # The TLS demand survives the partial link. Only the consumer supplies loader flags.
        for consumer in ((), ("lazy", "origin"), ("nodelete", "now")):
            check(command, work, lld, ("so", tls, False, False, consumer), False, "partial.o")
            count += 1
    return count


def target_pairs(work, commands):
    count = 0
    for arm in (False, True):
        if arm:
            target = "aarch64-linux-gnu"
            # A PAC property on the input keeps the reference's missing-property warning out of these cases.
            source = ('.section .note.gnu.property,"a",@note\n.p2align 3\n.long 4,16,5\n.asciz "GNU"\n'
                      '.long 0xc0000000,4,2,0\n.text\n.globl call\ncall: b external\n')
        else:
            target = "x86_64-linux-gnu"
            source = ('.text\n.globl call\ncall: jmp external@PLT\n.section .lrodata,"al"\n.quad 1\n'
                      '.section .lbss,"awl",@nobits\n.zero 8\n')
        subprocess.run(["clang", "--target=" + target, "-x", "assembler", "-c", "-", "-o", "pair.o"],
                       cwd=work, input=source, text=True, check=True)
        switches = ("pac-plt", "nopac-plt", "lrodata-after-bss", "nolrodata-after-bss")
        histories = [(), *((w,) for w in switches), *product(switches, repeat=2),
                     switches, switches[::-1], ("pac-plt", "lrodata-after-bss", "nopac-plt")]
        for words in histories:
            pac = next((w == "pac-plt" for w in reversed(words) if w in switches[:2]), False)
            large = next((w == "lrodata-after-bss" for w in reversed(words) if w in switches[2:]), False)
            for command in commands:
                image = work / "image"
                image.unlink(missing_ok=True)
                run = subprocess.run([*command, "--fatal-warnings", "-shared", *("-z" + w for w in words),
                                      "pair.o", "-o", "image"], cwd=work, capture_output=True, text=True, timeout=20)
                if pac and not arm:
                    if (run.returncode <= 0 or image.exists() or "pac-plt" not in run.stderr
                            or "only supported on aarch64" not in run.stderr.lower()):
                        raise ValueError((command, words, run.returncode, run.stderr))
                else:
                    if run.returncode or run.stderr:
                        raise ValueError((command, words, run.returncode, run.stderr))
                    elf = Elf(image.read_bytes())
                    sections = {s["name"]: s for s in elf.sections}
                    if arm:
                        plt = elf.body(sections[".plt"])
                        insns = [insn for insn, in struct.iter_unpack("<I", plt)]
                        if (0xd503219f in insns) != pac or tags(elf, (0x70000003,)) != ([(0x70000003, 0)] if pac else []):
                            raise ValueError((command, words, "unexpected AArch64 PAC instruction or tag"))
                    elif (sections[".lrodata"]["addr"] > sections[".lbss"]["addr"]) != large:
                        raise ValueError((command, words, "unexpected x86-64 large-section order"))
                count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bald", required=True, type=Path)
    parser.add_argument("--gnu-ld", default="ld.bfd")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        fixtures(work)
        bald = args.bald.resolve(strict=True)
        automatic = work / "bald"
        automatic.symlink_to(bald)
        for name, reference in [("ld.bfd", shutil.which(args.gnu_ld)), ("ld.lld", reference_lld("ld.lld"))]:
            if not reference:
                raise SystemExit("GNU ld is required")
            named = work / name
            named.symlink_to(bald)
            commands = [[reference], [named, "--no-fork"], [automatic, "-flavor", name, "--no-fork"]]
            if name == "ld.lld":
                commands.append([automatic, "--no-fork"])
            count = 0
            for index, case in enumerate(cases()):
                for command in commands:
                    check(command, work, name == "ld.lld", case, index % 2 == 0)
                    count += 1
            count += sum(partial_links(command, work, name == "ld.lld") for command in commands)
            print(f"{name}: {count} loader-flag links", flush=True)
            if name == "ld.lld":
                print(f"{target_pairs(work, commands)} LLD target-option links")


if __name__ == "__main__":
    main()
