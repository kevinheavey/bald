"""Switch between the worker and serial routes with one small selective edit."""
import struct
import subprocess

from lean_replay import lean_command
from link_history import Elf, assemble, install, mapped, require, symbols
import link_parallel_commit as commit
import link_parallel_history as large
import link_patch_cache as cache

INPUTS = [*large.INPUTS, "many.o"]
THREADS = 4


def generate(root, revision, side):
    # Only the first and last literals change. The unchanged middle
    # interval separates two protected pointers, both called at runtime.
    lo, hi = 3 + side, 70 - side
    assemble(root, "many", f"""
        .section .data.many,"aw",@progbits
        .globl many
        many:
        .byte {lo}
        .quad target0
        .byte 111,67
        .quad target1
        .byte {hi},{115+side},{41+side}
    """)
    first = """
        call *many+1(%rip)
        push %rax
    """
    second = """
        call *many+11(%rip)
        movzbl many(%rip),%ecx
        shl $8,%ecx
        or %ecx,%eax
        movzbl many+19(%rip),%ecx
        shl $16,%ecx
        or %ecx,%eax
        push %rax
    """
    return large.generate(root, revision, [(first, 73), (second, 74 | (lo << 8) | (hi << 16))])


def audit(path, revision, side, expect):
    large.audit(path, revision, expect)
    elf = Elf(path.read_bytes())
    syms = symbols(elf)
    want = struct.pack("<BQBBQBBB", 3 + side, syms["target0"]["value"], 111, 67,
                       syms["target1"]["value"], 70 - side, 115 + side, 41 + side)
    have = mapped(elf, syms["many"]["value"], len(want), 6)
    require(have == want, f"wrong selective copy in {path}")


def predict(root, ordinary, observed):
    for name in ["out", *INPUTS]:
        require((ordinary / name).read_bytes() == (observed / name).read_bytes(),
                f"different predecessor {name}")
    options = cache.prepare(root, ordinary, INPUTS)
    subprocess.run([*lean_command("LinkPatchBulk"), *options, "--grouped", root / "forecast-groups",
                    ordinary / "out", ordinary, root, root / "predicted", root / "forecast", *INPUTS],
                   check=True, timeout=1200)
    return options


def installed(work, root, result, prior, mixed):
    (work / "record-commit").unlink()
    (work / "record-groups").unlink()
    commit.events(work, INPUTS, result, False)
    count = large.COUNT + int(mixed)
    branch = str(not mixed).lower()
    expect = f"WINDOWS {branch} {branch} {count}"
    rows = (work / "events").read_text().splitlines()
    require([r for r in rows if r.startswith("WINDOWS ")] == [expect], rows)
    headers = (work / "obs-patch-groups").read_text().splitlines()
    windows = [r for r in headers if r.startswith("w ")]
    gaps = [r for r in headers if r.startswith("g ")]
    require(len(windows) == large.COUNT and len(gaps) == int(mixed), headers)
    if mixed:
        _, start, end, copies = gaps[0].split()
        require(int(end) - int(start) == 22 and copies == "2", gaps)
    intervals = 2 * count + 2 * int(mixed)
    require((work / "obs-patch-dirty").stat().st_size == 16 * intervals, "wrong dirty count")
    commit.replay(root, work, "accepted", THREADS, prior, grouped=True)


def mixed(root, linker, observer):
    root.mkdir()
    ordinary, observed = root / "ordinary", root / "observed"
    for work, program in ((ordinary, linker), (observed, observer)):
        work.mkdir()
        (work / "ld.lld").symlink_to(program)

    for index, (revision, side) in enumerate(((0, 0), (1, 1), (2, 1), (0, 0))):
        expect = generate(root, revision, side)
        if index:
            options = predict(root, ordinary, observed)
            prior = commit.identity(observed / "out")
            for name, dest in (("out", "previous"), ("cache", "prior-cache")):
                install(observed / dest, (observed / name).read_bytes())
            for path in observed.glob("obs-patch-*"):
                path.unlink()
            (observed / "record-commit").touch()
            (observed / "record-groups").touch()
        for work in (ordinary, observed):
            for name in INPUTS:
                install(work / name, (root / name).read_bytes())
            result = commit.invoke(work, INPUTS, THREADS, "patch" if index else "full", grouped=True)
            audit(work / "out", revision, side, expect)
            if index:
                require((work / "out").read_bytes() == (root / "predicted").read_bytes(),
                        "mixed patch differs from prediction")
                require(cache.compare(options, work) == 0, "unexpected hash updates")
        large.link(ordinary, THREADS, fresh=True, inputs=INPUTS)
        audit(ordinary / "fresh", revision, side, expect)
        ref = root / f"reference-{index}"
        subprocess.run([*lean_command("LinkReferenceMain"), "-o", ref, *INPUTS], cwd=root,
                       timeout=900, check=True)
        audit(ref, revision, side, expect)
        if index:
            installed(observed, root, result, prior, index != 2)
        else:
            seed = root / "seed"
            seed.mkdir()
            for name in ["out", *INPUTS]:
                install(seed / name, (ordinary / name).read_bytes())
        if index == 1:
            commit.completions(root, linker, observer, INPUTS, grouped=True)

    print("Matched the mixed edit, parallel edit and mixed undo with all 66 inputs", flush=True)
