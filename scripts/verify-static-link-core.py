"""Verify multi-object x86-64 ELF binding, placement, relocation, and repeated edits."""
import argparse
from collections import Counter
from itertools import permutations, product
import os
from pathlib import Path
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import assemble, build_linker, require, section, verify_policy_harnesses
from static_link_spec import Rejected, StaticLink, WIDTH


NOTE = '\n.section .note.GNU-stack,"",@progbits\n'
CLIENT = """
.text
.globl _start
_start:
    .byte 0xe8
    .long target - . - 4
    mov %eax, %ebx
    call *pointer(%rip)
    add %ebx, %eax
    add zero(%rip), %eax
    mov %eax, %edi
    mov $60, %eax
    syscall
.data
.balign 8
.globl pointer
pointer: .quad target
    .weak missing_optional
    .quad missing_optional + 7
    .quad target - . + 3
.bss
.balign 16
.globl zero
zero: .zero 13
"""
NAMES = ("client", "left", "right")
FIXED = {".text": 0x420000, ".data": 0x480000}


def provider(work, name, role, growth, shifted, value):
    label = "" if role == "absent" else f".{role} target\ntarget:"
    return assemble(work, f"""
        .text
        .balign {16 if name == 'left' else 8}
        .fill {3 * shifted},1,0x90
        {label}
        .fill {80 * growth},1,0x90
        movzbl literal(%rip), %eax
        ret
        .section .rodata
        .balign {8 if shifted else 4}
        .local literal
        literal: .byte {value}
        .data
        .balign 4
        .quad literal
        .long literal - . + 2
        .bss
        .balign 8
        .zero {5 + shifted}
    """ + NOTE)


def link(binary, root, order, cache, reserved, fixed, stripped=False, gc=False):
    run = subprocess.run([binary, "--no-fork", "--stats", "--threads=1", "-static", "-e", "_start",
                          "--incremental" if reserved else "--no-incremental", "--build-id=none",
                          *(["-s"] if stripped else []), *(["--gc-sections"] if gc else []),
                          *(f"--section-start={name}={base:#x}" for name, base in fixed.items()),
                          "-o", "out", *(name + ".o" for name in order)], cwd=root,
                         env=dict(os.environ, BALD_CACHE=str(cache), BALD_INTERNAL_REPLACE_SPACING="0"),
                         capture_output=True, text=True, timeout=30)
    return run.returncode, run.stderr + run.stdout


def validate_with_rust(validator, root, order, reserved, fixed, *, stripped=False, gc=False,
                       image="out", contradiction=None):
    args = [validator]
    if reserved:
        args.append("--reserved")
    if stripped:
        args.append("--stripped")
    if gc:
        args.append("--gc-sections")
    for name, base in fixed.items():
        args.extend(("--" + name[1:], hex(base)))
    args.extend([image, *(name + ".o" for name in order)])
    run = subprocess.run(args, cwd=root, capture_output=True, text=True, timeout=30)
    expected = 1 if contradiction else 0
    require(run.returncode == expected, f"{args}: expected {expected}, exit {run.returncode}, {run.stderr}")
    if contradiction:
        require(contradiction in run.stderr, f"{args}: expected {contradiction!r}, got {run.stderr}")
    return run


def check(binary, root, order, images, status, reserved, fixed, cache=0, validator=None):
    for name, image in images.items():
        path = root / (name + ".o")
        if not path.exists() or path.read_bytes() != image:
            path.write_bytes(image)
    output = root / "out"
    if not cache:
        output.unlink(missing_ok=True)
    code, trace = link(binary, root, order, cache, reserved, fixed)
    try:
        spec = StaticLink([images[n] for n in order], reserved)
        # Rejected range trials have explicitly placed targets and sites.
        if status is None:
            list(spec.contributions({".text": fixed[".text"], ".data": fixed[".data"], ".rodata": 0, ".bss": 0}))
    except Rejected as error:
        require(status is None and code > 0 and str(error) in trace and not output.exists(),
                f"expected {error}, exit {code}, output exists {output.exists()}: {trace}")
        return "rejection", None
    require(code == 0 and status is not None, f"unexpected result {code}: {trace}")
    address = spec.check_image(output, fixed)["target"]
    if validator:
        validate_with_rust(validator, root, order, reserved, fixed)
    result = subprocess.run([output], timeout=3).returncode
    require(result == status, f"Linux exit status {result}, expected {status}")
    route = "patch" if "patch-link:" in trace else "null" if "null-link:" in trace else "full"
    return route, address


def check_corruptions(path, spec, validator, order):
    original = path.read_bytes()
    elf = Elf(original)
    text = section(elf, ".text")
    data = section(elf, ".data")
    # In forward order _start begins with E8 disp32, and the first data
    # contribution is a function pointer. The last writable LOAD owns BSS.
    require(original[text["offset"]] == 0xe8, "expected entry call")
    index = next(i for i, p in enumerate(elf.segments) if p["type"] == 1 and p["flags"] == 6
                 and p["memsz"] > p["filesz"])
    ph = elf.phoff + index * elf.phentsize
    symtab = section(elf, ".symtab")
    # All 32 translation units define their own local visits counter.
    local = next(i for i, s in enumerate(elf.symbols(symtab)) if s["bind"] == 0 and s["name"] == "visits")
    local_value = symtab["offset"] + local * symtab["entsize"] + 8
    damaged = path.with_name("damaged")
    corruptions = (
        (text["offset"] + 1, None, "relocation type 4 at 0x1 "),
        (data["offset"], None, "relocation type 1 at 0x0 "),
        (ph + 4, None, "permissions for .data"),
        (ph + 40, original[ph + 32:ph + 40], "unmapped section"),
        (local_value, None, 'missing local "visits"'),
    )
    for offset, replacement, reason in corruptions:
        image = bytearray(original)
        if replacement is None:
            image[offset] ^= 1
        else:
            image[offset:offset + len(replacement)] = replacement
        damaged.write_bytes(image)
        if validator:
            validate_with_rust(validator, path.parent, order, False, {}, image="damaged", contradiction=reason)
        try:
            spec.check_image(damaged, {})
        except ValueError:
            continue
        raise AssertionError(f"checker accepted damaged image at file offset {offset:#x}")
    return len(corruptions)


def build_chain(root, count, flags):
    # Cross-translation-unit constants prevent the C compiler from folding the
    # expected checksum. Every input owns a function, pointer, constant and BSS.
    start = assemble(root, """
        .text
        .globl _start
        _start:
            call stage0
            mov %eax, %edi
            mov $60, %eax
            syscall
    """ + NOTE)
    (root / "start.o").write_bytes(start)
    images = {"start": start}
    for i in range(count):
        following = (i + 1) % count
        tail = "5" if i + 1 == count else (f"pointer{i}()" if i % 2 else f"stage{following}()")
        source = f"""
            extern int stage{following}(void);
            extern const unsigned char literal{following}[2];
            int (*pointer{i})(void) = stage{following};
            const unsigned char literal{i}[2] = {{ {i + 1}, {i} }};
            static unsigned visits;
            int stage{i}(void) {{
                return {tail} + literal{following}[0] + visits++;
            }}
        """
        obj = root / f"m{i}.o"
        subprocess.run(["gcc", "-c", "-x", "c", "-", "-o", obj, "-O1", "-ffreestanding", "-fno-pie",
                        "-fno-common", "-fno-merge-constants", "-fno-asynchronous-unwind-tables",
                        "-fno-stack-protector", "-fno-optimize-sibling-calls", "-fcf-protection=none", *flags],
                       input=source, text=True, check=True)
        images[f"m{i}"] = obj.read_bytes()
    return images


def compiled_chain(binary, root, validator=None):
    count = 32
    counts = Counter()
    modes = (False, True) if validator else (False,)
    for split, unwind in product(modes, repeat=2):
        flags = ["-ffunction-sections", "-fdata-sections"] if split else []
        if unwind:
            flags.append("-fasynchronous-unwind-tables")
        images = build_chain(root, count, flags)
        for reverse, gc, stripped in product((False, True), modes, modes):
            names = list(reversed(images)) if reverse else list(images)
            # The Python reference also exercises reserved slots on plain objects.
            plain = not (flags or gc)
            for reserved in ((False, True) if plain else (False,)):
                code, trace = link(binary, root, names, 0, reserved, {}, stripped=stripped, gc=gc)
                require(code == 0, trace)
                path = root / "out"
                if plain and not stripped:
                    spec = StaticLink((images[n] for n in names), reserved)
                    spec.check_image(path, {})
                    if not (reverse or reserved):
                        rejected = check_corruptions(path, spec, validator, names)
                        if validator:
                            counts["damaged image rejected"] += rejected
                if validator:
                    run = validate_with_rust(validator, root, names, reserved, {}, stripped=stripped, gc=gc)
                    if not reserved:
                        print(f"compiled {split=} {unwind=} {reverse=} {gc=} {stripped=}: "
                              f"{(run.stderr or run.stdout).strip()}")
                result = subprocess.run([path], timeout=3).returncode
                require(result == (5 + sum(range(1, count + 1))) % 256, f"compiled program exited {result}")
                if not validator:
                    counts["compiled program"] += 1
                elif reserved:
                    counts["compiled reserved"] += 1
                else:
                    counts["compiled verified"] += 1
    return counts


def verify(binary, root, validator=None):
    from concurrent.futures import ThreadPoolExecutor

    client = assemble(root, CLIENT + NOTE)
    roles = ("weak", "globl", "absent")
    templates = {}
    for role, grow, shift in product(roles, range(2), range(2)):
        for value in (9, 10):
            templates[("left", role, grow, shift, value)] = provider(root, "left", role, grow, shift, value)
        if grow == 0:
            templates[("right", role, 0, shift, 27)] = provider(root, "right", role, 0, shift, 27)

    def objects(left, right, growth, shifted, edit=0):
        return {
            "client": client,
            "left": templates[("left", left, growth, shifted, 9 + edit)],
            "right": templates[("right", right, 0, 1 - shifted, 27)],
        }

    def run_cold(order):
        local = Counter()
        with tempfile.TemporaryDirectory(dir=root) as directory:
            job = Path(directory)
            for left, right, growth, shifted, reserved in product(roles, roles, range(2), range(2), (False, True)):
                providers = [(n, left if n == "left" else right) for n in order if n != "client"]
                strong = [n for n, role in providers if role == "globl"]
                weak = [n for n, role in providers if role == "weak"]
                winner = (strong or weak or [None])[0]
                status = None if len(strong) > 1 or winner is None else 2 * (9 if winner == "left" else 27)
                route, _ = check(binary, job, order, objects(left, right, growth, shifted), status,
                                 reserved, FIXED, validator=validator)
                local["cold " + route] += 1
        return local

    # Derive boundary addends from input geometry, before reading any output.
    # The extra field lives in non-executed data so the program still runs.
    def run_range(kind, spelling):
        local = Counter()
        with tempfile.TemporaryDirectory(dir=root) as directory:
            job = Path(directory)
            images = objects("weak", "globl", 0, 0)

            def client_field(addend):
                extra = f".data\nfield: .space {WIDTH[kind]},0xcc\n.reloc field, R_X86_64_{spelling}, target+({addend})"
                return assemble(job, CLIENT + extra + NOTE)

            images["client"] = client_field(0)
            spec = StaticLink([images[n] for n in NAMES], False)
            _, file, index = spec.definitions["target"]
            target = spec.address(FIXED, file, index)
            # Three eight-byte words precede the field in the first .data contribution.
            origin = target - (FIXED[".data"] + 24 if kind in (2, 4, 24) else 0)
            if WIDTH[kind] == 8:
                trials = [(n, True) for n in (-(1 << 63), -1, 0, (1 << 63) - 1)]
            else:
                low, high = (0, (1 << 32) - 1) if kind == 10 else (-(1 << 31), (1 << 31) - 1)
                trials = [(value - origin, low <= value <= high) for value in (low - 1, low, high, high + 1)]
            for addend, fits in trials:
                images["client"] = client_field(addend)
                route, _ = check(binary, job, NAMES, images, 54 if fits else None, False, FIXED, validator=validator)
                local["range " + route] += 1
        return local

    # The caller object stays byte-identical while a function moves and a new
    # strong definition replaces a weak one. After each fallback, patch again.
    def run_warm(order):
        local = Counter()
        with tempfile.TemporaryDirectory(dir=root) as directory:
            job = Path(directory)
            cache = job / "cache"
            previous = None
            saw_fallback = False
            states = [("weak", "weak", 0, 0, 0), ("weak", "weak", 0, 0, 1), ("weak", "weak", 0, 0, 1),
                      ("weak", "weak", 1, 1, 1), ("weak", "globl", 1, 1, 1), ("globl", "weak", 1, 1, 1),
                      ("globl", "weak", 1, 1, 0)]
            for step, (left, right, growth, shifted, edit) in enumerate(states):
                winner = "right" if right == "globl" else "left" if left == "globl" else next(n for n in order if n != "client")
                status = 2 * (9 + edit if winner == "left" else 27)
                images = objects(left, right, growth, shifted, edit)
                # Hold out the prior executable during two body edits and the
                # transfer of strong ownership. The inputs alone must expose it.
                stale = validator and step in (1, 5, 6)
                if stale:
                    (job / "previous").write_bytes((job / "out").read_bytes())
                route, address = check(binary, job, order, images, status, True, {}, cache, validator)
                if stale:
                    validate_with_rust(validator, job, order, True, {}, image="previous", contradiction="contradiction:")
                    local["stale image rejected"] += 1
                if step in (1, 6):
                    require(route == "patch", f"body edit requires patch, got {route} in {order}")
                if step == 2:
                    require(route == "null", "identical input requires a cache hit")
                saw_fallback |= step != 0 and route == "full"
                if step == 5:
                    require(address != previous, "winner changed without moving the call target")
                previous = address
                local["warm " + route] += 1
            require(saw_fallback, "trace did not exercise a fallback")
        return local

    def run_compiled():
        with tempfile.TemporaryDirectory(dir=root) as directory:
            return compiled_chain(binary, Path(directory), validator)

    orders = list(permutations(NAMES))
    range_specs = ((1, "64"), (2, "PC32"), (4, "PLT32"), (10, "32"), (11, "32S"), (24, "PC64"))
    tasks = [
        *(lambda o=order: run_cold(o) for order in orders),
        *(lambda k=kind, sp=spelling: run_range(k, sp) for kind, spelling in range_specs),
        *(lambda o=order: run_warm(o) for order in orders),
        run_compiled,
    ]
    counts = Counter()
    with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 4)) as pool:
        for future in [pool.submit(task) for task in tasks]:
            counts.update(future.result())
    return counts


def verify_proofs():
    root = Path(__file__).resolve().parents[1]
    subprocess.run(["cargo", "test", "--locked", "-p", "bald-layout-assign-addresses", "--test", "static_loads"],
                   cwd=root, check=True)
    verify_policy_harnesses(
        ["replaced_64", "replaced_pc32", "replaced_plt32", "replaced_32", "replaced_32s", "replaced_pc64",
         "bind_place_and_relocate_two_names"],
        ["backward call through permuted caller slots", "forward call through displaced weak definition",
         "an unrepresentable word is refused", "a representable word is published"],
        package="bald-elf-replace-reloc", extra_args=("-Z", "stubbing"))
    verify_policy_harnesses(
        ["emitted_loads_map_file_bytes_and_exclude_bss"],
        ["first BSS byte has no file offset", "last initialized byte has a file offset"],
        package="bald-elf-replace-elf")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path)
    parser.add_argument("--validator", type=Path, help="also check every successful link with bald-validate")
    parser.add_argument("--with-proofs", action="store_true", help="also run the Kani and Rust layout checks")
    parser.add_argument("--check-image", type=Path, help="validate an existing static executable against its ordered inputs")
    parser.add_argument("--reserved", action="store_true", help="the supplied image uses --incremental text slots")
    parser.add_argument("objects", type=Path, nargs="*", help="ordered direct .o files for --check-image")
    args = parser.parse_args()
    if args.check_image:
        if not args.objects or args.linker or args.with_proofs or args.validator:
            parser.error("--check-image takes ordered objects and optionally --reserved")
        StaticLink((p.read_bytes() for p in args.objects), args.reserved).check_image(args.check_image, {})
        print(f"Verified {args.check_image} against {len(args.objects)} objects")
        raise SystemExit(0)
    if args.objects or args.reserved:
        parser.error("ordered objects and --reserved require --check-image")
    if args.with_proofs:
        verify_proofs()
    binary = args.linker.resolve(strict=True) if args.linker else build_linker()
    with tempfile.TemporaryDirectory(prefix="bald-static-link-") as tmp:
        validator = args.validator.resolve(strict=True) if args.validator else None
        print(dict(sorted(verify(binary, Path(tmp), validator).items())))
