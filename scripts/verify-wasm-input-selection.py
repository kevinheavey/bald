"""Compare the library selected by -l with a direct link to the expected file."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

from reference_lld import reference_lld


def input_spellings():
    fixture = Path(__file__).resolve().parents[1] / "crates/bald-wasm-args/tests/data/llvm-options.txt"
    for line in fixture.read_text().splitlines():
        if line.startswith("#"):
            continue
        target, form, *words = line.split()
        if target in ("Bstatic", "Bdynamic", "library", "library_path"):
            for word in words:
                yield target, form, word


def operand_forms(word, form, value):
    if form not in ("separate", "joined", "joined-or-separate"):
        raise ValueError((word, "unexpected operand form", form))
    if form != "joined":
        yield [word, value]
    if form != "separate":
        yield [word + value]


def compare(linker, reference, work):
    def run(*args, **kwargs):
        return subprocess.run(args, cwd=work, capture_output=True, timeout=20, **kwargs)

    def compile_object(path, source):
        run("clang", "--target=wasm32", "-fPIC", "-x", "c", "-c", "-", "-o", path,
            input=source, text=True, check=True)

    compile_object("root.o", "extern int pick(void); int start(void) { return pick(); }")
    for index, directory in enumerate(("first", "second", "archives")):
        (work / directory).mkdir()
        obj = f"{directory}/pick.o"
        compile_object(obj, f"int pick(void) {{ return {1 + index}; }}")
        run("llvm-ar", "rcs", f"{directory}/libpick.a", obj, check=True)
        if directory != "archives":
            run(reference, "--shared", "--experimental-pic", "--export=pick", f"--soname={directory}.so",
                obj, "-o", f"{directory}/libpick.so", check=True)
    (work / "shadow/libpick.a").mkdir(parents=True)

    exact_names = ["λ.a"]
    if os.name != "nt":
        exact_names.append(":λ.a")
    for name in exact_names:
        shutil.copyfile(work / "first/libpick.a", work / "first" / name)
    library_files = {"libpick.a", "libpick.so", *exact_names}

    def image(driver, flags, reject=False):
        path = work / "out.wasm"
        path.unlink(missing_ok=True)
        archive = work / "repro.tar"
        archive.unlink(missing_ok=True)
        p = run(driver, "--reproduce=repro.tar", "--no-entry", "--export=start", "--experimental-pic", "root.o",
                *flags, "-o", path, text=True)
        if reject:
            if p.returncode <= 0 or path.exists():
                raise ValueError((driver, flags, "expected rejection without an image", p.stderr))
            return None
        if p.returncode or not path.is_file():
            raise ValueError((driver, flags, p.stderr))
        with tarfile.open(archive) as repro:
            selected = [Path(member).parts[-2:] for member in repro.getnames()
                        if Path(member).name in library_files]
        if len(selected) != 1:
            raise ValueError((driver, flags, selected))
        return path.read_bytes(), selected[0]

    count = 0
    for driver in (reference, linker):
        # The image exposes which static code was included. The reproducer
        # also identifies the actual path when two DSOs yield the same image.
        controls = {path: image(driver, ["--shared", path]) for path in (
            "first/libpick.a", "second/libpick.a", "archives/libpick.a", "first/libpick.so", "second/libpick.so")}
        if len(set(controls.values())) != len(controls):
            raise ValueError(f"{driver}: indistinguishable fixtures")
        for dirs in (["first", "second"], ["second", "first"], ["archives", "second"]):
            for output, default_dynamic in (([], False), (["--shared"], True), (["--pie"], True)):
                for policy, dynamic in (([], default_dynamic), (["-Bstatic"], False), (["-Bdynamic"], True)):
                    for later in ([], ["-Bstatic"], ["-Bdynamic"]):
                        suffix = "so" if dynamic and dirs[0] != "archives" else "a"
                        search = [f"-L{directory}" for directory in dirs]
                        chosen = f"{dirs[0]}/libpick.{suffix}"
                        flags = [*policy, "-lpick", *later, *search, *output]
                        expected = image(driver, [*policy, chosen, *later, *search, *output])
                        if image(driver, flags) != expected:
                            raise ValueError((driver, flags, chosen))
                        count += 1
        # Exercise every exact LLVM alias for these families. The contrary
        # switch after the library must leave the already captured policy intact.
        for target, form, word in input_spellings():
            if target in ("Bstatic", "Bdynamic"):
                dynamic = target == "Bdynamic"
                opposite = "-Bstatic" if dynamic else "-Bdynamic"
                flags = [opposite, word, "-lpick", opposite, "-Lfirst", "--shared"]
                expected = controls["first/libpick.so" if dynamic else "first/libpick.a"]
                if image(driver, flags) != expected:
                    raise ValueError((driver, flags, "incorrect positional search mode"))
                count += 1
                continue
            is_library = target == "library"
            value = "pick" if is_library else "first"
            for operand in operand_forms(word, form, value):
                flags = ([*operand, "-Lfirst"] if is_library else ["-lpick", *operand]) + ["--shared"]
                if image(driver, flags) != controls["first/libpick.so"]:
                    raise ValueError((driver, flags, "incorrect library or search path"))
                count += 1
        for name in exact_names:
            flags = ["--library", ":" + name, "-Lfirst"]
            if image(driver, flags) != image(driver, [f"first/{name}"]):
                raise ValueError((driver, flags, "exact library name changed"))
            count += 1
        for dirs, name, expected in (
            (["first", "second"], "libpick.a", "first/libpick.a"),
            (["first", "second"], "/libpick.a", "first/libpick.a"),
            (["second/", "first"], "///libpick.a", "second/libpick.a"),
            ([""], str(work / "second/libpick.a"), "second/libpick.a"),
            (["first"], str(work / "second/libpick.a"), None),
            (["shadow", "second"], "libpick.a", None),
            (["first"], "absent.a", None),
        ):
            flags = [part for d in dirs for part in ("-L", d)] + [f"-l:{name}"]
            got = image(driver, flags, reject=expected is None)
            if expected and got != image(driver, [expected]):
                raise ValueError((driver, flags, expected))
            count += 1
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--reference", help="defaults to the pinned Rust toolchain wasm-ld")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        count = compare(args.linker.absolute(), args.reference or reference_lld("wasm-ld"), Path(temp))
    print(f"Verified {count // 2} library selections on each linker.")
