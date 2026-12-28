"""Compare the runtime record with LINK, then train and optimize entirely through Bald."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

SOURCE = """
__declspec(noinline) int branch(int x) {
    if (x > 3) throw x;
    return x + x;
}
int main(int argc, char **) {
    try { return branch(argc) == 2 ? 0 : 1; }
    catch (int x) { return x; }
}
"""

CASES = [
    ("/GENPROFILE:PGD=Test Run.pgd,exact,counter32,path,trackeh,memmin=1234567,memmax=3456789",
     "/USEPROFILE:PGD=Test Run.pgd,aggressive", "Test Run.pgd"),
    ("/FASTGENPROFILE:counter64,noexact,nopath,notrackeh", "/USEPROFILE", "test.pgd"),
    ("/FASTGENPROFILE", "/USEPROFILE", "test.pgd"),
    ("/LTCG:PGI", "/LTCG:PGU", "test.pgd"),
    ("/LTCG:PGINSTRUMENT", "/LTCG:PGOPTIMIZE", "test.pgd"),
]


def runtime(image):
    data = image.read_bytes()
    start = data.index(b'POGO,\0\0\0')
    # Compare the machine, probe flags, function and arc counts and memory reservations.
    return (data[start + 12:start + 28], data[start + 80:start + 84], data[start + 284:start + 288])


def check(bald, arch, tools, env, work):
    def run(*args, expected=0):
        result = subprocess.run(args, cwd=work, env=env, capture_output=True, timeout=45)
        output = result.stdout + result.stderr
        if result.returncode != expected:
            raise RuntimeError(f"{args} exited {result.returncode}: {output!r}")
        return output

    (work / "main.cpp").write_text(SOURCE, encoding="ascii")
    run(tools / "cl.exe", "/nologo", "/O2", "/EHsc", "/GL", "/c", "main.cpp")
    for gen, use, pgd in CASES:
        print(arch, gen, use, flush=True)
        flags = ["/nologo", "/ltcg", "/out:test.exe", "main.obj"]
        image = work / "test.exe"
        database = work / pgd
        run(tools / "link.exe", *flags, gen)
        reference = runtime(image)
        image.unlink()
        database.unlink()
        driver = [bald, "--flavor", "lld-link", *flags]
        run(*driver, gen)
        actual = runtime(image)
        if reference != actual:
            raise RuntimeError(f"PGO runtime record differs: {reference!r} vs {actual!r}")
        data = database.read_bytes()
        info = data.index(b'POGO,\0\0\0')
        if any(data[info + i:info + i + 4] != value for i, value in zip((80, 284), actual[1:])):
            raise RuntimeError("PGD memory reservations differ from the runtime record")
        run(image)
        if not list(work.glob("*.pgc")):
            raise RuntimeError("no counts from training")
        report = run(*driver, use)
        if b"profiled functions" not in report:
            raise RuntimeError(f"C2 did not report profile use: {report!r}")
        run(image)
        run(image, "cold", expected=1)
        run(image, "a", "b", "c", expected=4)
        for path in work.glob("*.pgc"):
            path.unlink()
        database.unlink()


def main():
    bald = Path(sys.argv[1]).resolve()
    host = Path(shutil.which("cl.exe")).parent.parent
    native = os.environ["VSCMD_ARG_TGT_ARCH"]
    for arch in ([native, "x86"] if native == "x64" else [native]):
        env = os.environ.copy()
        if arch == "x86":
            env["LIB"] = ";".join(str(Path(p).with_name(arch)) if Path(p).name.lower() == "x64" else p
                                  for p in env["LIB"].split(";"))
        with tempfile.TemporaryDirectory() as directory:
            if arch == "x86":
                # The x64 developer environment puts the host runtime on PATH.
                shutil.copy(host.parent / "Hostx86" / arch / "pgort140.dll", directory)
            check(bald, arch, host / arch, env, Path(directory))


if __name__ == "__main__":
    main()
