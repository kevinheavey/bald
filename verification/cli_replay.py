"""Check the Lean ELF argument rules against the parser, without linking."""
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import tempfile

from link_probe import build_probe
from link_reference_tools import check_linkers

HERE = Path(__file__).resolve().parent
MODES = ("-r", "-pie", "-shared", "-no-pie")
LOCAL = ("-Bstatic", "-Bdynamic", "--as-needed", "--no-as-needed",
         "--whole-archive", "--no-whole-archive",
         "--copy-dt-needed-entries", "--no-copy-dt-needed-entries")
BRACKETS = ("--push-state", "--pop-state")


def cases():
    yield ()
    aliases = ("--relocatable", "--shared", "-Bshareable", "--pic-executable", "--no-pie",
               "-dn", "-non_shared", "-dy", "-call_shared")
    for a, b in product(aliases, (*MODES, *LOCAL, *aliases)):
        yield (a, "-l", "one", b, "-l", "two")
        yield ("-o", a, "-l", b)
    policy = ("--unresolved-symbols=report-all", "--unresolved-symbols=ignore-all",
              "--unresolved-symbols=ignore-in-object-files", "--unresolved-symbols=ignore-in-shared-libs",
              "-z defs", "-z undefs", "--allow-shlib-undefined", "--no-allow-shlib-undefined",
              "--warn-unresolved-symbols", "--error-unresolved-symbols", "--noinhibit-exec",
              "--fatal-warnings", "--no-fatal-warnings", "-w")
    for triple in product((*MODES, *policy), repeat=3):
        yield tuple(" ".join(triple).split())
    for a, b in product(policy, repeat=2):
        yield tuple(f"{a} -shared --push-state {b} -no-pie --pop-state".split())
    for size in range(1, 6):
        yield from product(MODES, repeat=size)
    for first, last in product(MODES, repeat=2):
        yield (first, "--", last)
        yield (first, last, "--", "-no-pie")
        for key, value in product(("-o", "-l"), (*MODES, "--")):
            yield (first, key, value, last)
            yield (first, key, value, "--", last)
    for key in ("-l", "-o"):
        yield (key,)
        for w in (*MODES, *LOCAL, *BRACKETS, "-l", "-o", "--", "-mi386pep", "λ"):
            yield (key, w, "-l", "after")
            yield ("--push-state", key, w, "--pop-state", "-l", "x")
    for a, b, c in product((*MODES, *LOCAL, *BRACKETS), repeat=3):
        yield (a, "-l", "one", b, "-l", "two", c, "-l", "one")
        yield (a, "--push-state", b, "--push-state", c, "-l", "in",
               "--pop-state", "-l", "mid", "--pop-state", "-l", "out")
    yield (*(["--push-state", "--whole-archive"] * 64), *(["--pop-state"] * 64), "-l", "last")


def driver_cases():
    words = ("-m", "-o", "-L", "--threads", "--", "i386pe", "i386pep",
             "elf_x86_64", "-mi386pep", "-melf_x86_64", "2")
    yield ()
    for size in range(1, 4):
        yield from product(words, repeat=size)
    names = ("i386pe", "i386pep", "gldi386pe", "arm64pe", "arm64ecpe", "thumb2pe", "elf_x86_64")
    for a, b in product(names, repeat=2):
        yield ("-m", a, "-m", b)
        yield ("-m", a, "-o", "-m", b)
        yield ("-m", a, "--", "-m", b)
    for name in ("gldi386pe", "gldi386pep", "gldarm64pe", "gldarm64ecpe", "gldthumb2pe", "gldgldi386pep", "gld"):
        for group in (("-m", name), ("-m" + name,)):
            yield group
            yield ("-o", *group)
            yield ("--", *group)
            yield ("-m", "i386pe", *group)
            yield (*group, "-m", "elf_x86_64")
    for head in ("--threads", "-threads", "-G"):
        yield (head,)
        for n in ("", "0", "0Xff", "0x", "0b22", "0o8", "0O7", "123abc", "-123", "10",
                  "λ", "0λ", "0xλ", "１", "0B", "0xFa", "09", "0b", "0o", "0XFz", "-m", "--"):
            yield (head, n, "-m", "i386pep")

    cpu = ("-m486", *(f"-mips{n}" for n in range(1, 6)),
           *(f"-mips{bits}{rev}" for bits in (32, 64) for rev in ("", "r2", "r3", "r5", "r6")))
    # A recognized long name keeps its role with a joined value.
    # mri-script needs two dashes and is still an emulation with one.
    long_m = ("-mllvm=λ", "-mllvm==", "-map-whole-file=all", "-max-cache-siz=1", "-msvc-ltcg=x",
              "-mcpu=", "-mri-script=x", "-mllvmλ=x", "-mλ=😀", "-mips1=2")
    for word in (*cpu, *long_m, "-mips32r4", "-mips64r1", "-mips6", "-mλ", "-m😀", "-m=gldi386pe"):
        yield (word,)
        yield ("-m", "i386pep", word)
        yield ("-m", "i386pe", "-o", word)
        yield ("-m", "i386pep", "--", word)
        yield ("-m", "i386pe", word, "-heap", "--rsp-quoting=windows")

    varying = ("-heap", "--heap", "--stack", "--shuffle-sections", "-shuffle-sections",
               "-G", "-mllvm", "-m486")
    targets = ("i386pe", "gldi386pep", "elf_x86_64")
    windows = "--rsp-quoting=windows"
    for head, a, b in product(varying, targets, targets):
        yield (head, "-m", a, "-m", b)
        yield ("-m", a, head, "-m", b)
        yield ("-m", a, head, "--", "-m", b)
        yield (head, "-m" + a, "-m" + b)
        yield ("-m", a, head, windows, "-m", b)
        yield ("-m", a, head, "--rsp-quoting", "windows")
        yield ("-m" + a, head, windows)
        yield ("-m", a, head, "-m", b, head, "-m", a, head, windows)
    for flag in (windows, "--rsp-quoting=posix", "-rsp-quoting=windows", "-rsp-quoting=posix"):
        for value in ("windows", "posix", "bad", windows):
            yield (flag, "--rsp-quoting", value)
            yield ("--", flag, "-rsp-quoting", value)
            yield ("-o", flag, "-rsp-quoting", value)
    for name in targets:
        yield ("-m", name, "-heap", windows)
        yield ("-m", name, "-heap", "--rsp-quoting", "windows")
        yield ("-m", name, "--rsp-quoting=posix", "-heap", windows)


def info_cases():
    groups = (("--help",), ("--version",), ("-v",), ("-V",), ("entry.o",), ("-l", "core"),
              ("-o", "--help"), ("-o", "-v"), ("-l", "--version"), ("--bad-info-option",))
    for size in range(4):
        for selected in product(groups, repeat=size):
            yield tuple(word for group in selected for word in group)


def archive_cases():
    delimiters = ("--start-group", "--end-group", "--start-lib", "--end-lib")
    for size in range(6):
        for seq in product(delimiters, repeat=size):
            yield tuple(w for edge in seq for w in ("a.o", edge))
    for size in range(1, 5):
        for seq in product(("-(", "-)", "--start-lib", "--end-lib"), repeat=size):
            yield tuple(w for edge in seq for w in (edge, "-l", "core"))
    for opt in (*delimiters, "-(", "-)", "-r", "-Bstatic", "--allow-multiple-definition", "--"):
        yield ("-o", opt)
        yield ("-l", opt)
        yield ("a.o", "--", opt)
    toggles = (("-Bstatic",), ("-Bdynamic",), ("-static",), ("-r",), ("-no-pie",), ("-l", "core"), ("a.o",))
    defs = (("--allow-multiple-definition",), ("--no-allow-multiple-definition",), ("-z", "muldefs"))
    for options, limit in ((toggles, 4), (defs, 5)):
        for size in range(1, limit + 1):
            for seq in product(options, repeat=size):
                yield tuple(w for option in seq for w in option)


def probes(root):
    events = subprocess.run(
        ["cargo", "build", "--locked", "--no-default-features", "-p", "bald-args",
         "--message-format=json-render-diagnostics"],
        cwd=HERE.parent, check=True, text=True, stdout=subprocess.PIPE,
    ).stdout
    artifacts = [e for e in map(json.loads, events.splitlines()) if e["reason"] == "compiler-artifact"]
    exe = root / "cli_probe"
    build_probe(HERE / "cli_probe.rs", exe, {"bald_args", "bald_args_common", "bald_par"},
                events=artifacts)
    rsp = root / "cli_response_probe"
    build_probe(HERE / "cli_response_probe.rs", rsp, {"bald_response_bytes"}, events=artifacts)
    driver = root / "cli_driver_probe"
    build_probe(HERE / "cli_driver_probe.rs", driver, {"bald_args_pe_gnu", "bald_driver_options"},
                events=artifacts)
    info = root / "cli_info_probe"
    build_probe(HERE / "cli_info_probe.rs", info,
                {"bald_args", "bald_args_native", "bald_input_format", "bald_par"}, events=artifacts)
    archive = root / "cli_bracket_probe"
    build_probe(HERE / "cli_bracket_probe.rs", archive,
                {"bald_args", "bald_args_diagnostics", "bald_par"}, events=artifacts)
    return exe, rsp, driver, info, archive


def compare(env, lean, model, exe, inputs):
    data = "\n".join(inputs) + "\n"

    def run(cmd, *, capture=False):
        try:
            result = subprocess.run(cmd, cwd=HERE, env=env, input=data, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE if capture else None,
                                    check=True)
        except subprocess.CalledProcessError as e:
            if e.stderr:
                print(e.stderr)
            raise
        return result.stdout.splitlines()

    expected = run([*lean, "--run", model])
    # The archive probe checks retained warnings per invocation. Avoid printing
    # hundreds of expected missing --end-group diagnostics a second time.
    observed = run([exe], capture=model == "CliBracketReplay.lean")
    for argv, want, got in zip(inputs, expected, observed, strict=True):
        if got != want:
            raise SystemExit(f"{argv!r}\nLean: {want}\nBald: {got}")


def main():
    check_linkers()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        env = dict(os.environ, LEAN_PATH=str(root))
        env.pop("LDEMULATION", None)
        lean = ["lean", "-DwarningAsError=true"]
        for module in ("CliMode", "CliPolicy", "CliArgs", "CliHistory", "CliDeferred",
                       "CliSlots", "CliGroups", "CliInfo", "CliQuote", "CliDriver", "CliChoice",
                       "CliOffers", "CliSource", "CliResponse", "CliMultiple", "CliBracketState"):
            subprocess.run([*lean, "-o", root / f"{module}.olean", f"{module}.lean"],
                           check=True, cwd=HERE, env=env)
        inputs = ["\t".join((driver, *args))
                  for driver in ("ld.bfd", "ld.lld") for args in cases()]
        tuning = ("--threads=x", "--threads=2", "--threads=4097", "--threads=4096", "--threads=0",
                  "--error-limit=x", "--error-limit=0", "--error-limit=13",
                  "--hash-style=bad", "--hash-style=sysv", "--hash-style=gnu")
        for size in range(1, 5):
            inputs.extend("\t".join(("ld.lld", *args)) for args in product(tuning, repeat=size))
        exe, rsp, driver, info, archive = probes(root)
        compare(env, lean, "CliReplay.lean", exe, inputs)
        print(f"ELF CLI: {len(inputs)} invocations agree")
        queries = ["\t".join((program, *args)) for program in ("ld.bfd", "ld.lld") for args in info_cases()]
        compare(env, lean, "CliInfoReplay.lean", info, queries)
        print(f"Information requests: {len(queries)} parser outcomes agree")
        archives = ["\t".join((program, *args, "entry.o"))
                    for program in ("ld.bfd", "ld.lld") for args in archive_cases()]
        compare(env, lean, "CliBracketReplay.lean", archive, archives)
        print(f"Groups, library search and multiple definitions: {len(archives)} parser outcomes agree")
        drivers = ["\t".join((program, front, env_name, *args))
                   for program in ("ld", "ld.bfd", "ld.lld", "bald", "x86_64-linux-gnu-LD.BFD.EXE")
                   for front, env_name in (("0", ""), ("1", ""), ("0", "gldi386pe"), ("1", "elf_x86_64"))
                   for args in driver_cases()]
        compare(env, lean, "CliDriverReplay.lean", driver, drivers)
        print(f"Driver: {len(drivers)} selections and operand partitions agree")
        rows = subprocess.run([*lean, "--run", "CliResponseReplay.lean"], cwd=HERE,
                              env=env, check=True, stdout=subprocess.PIPE).stdout
        subprocess.run([rsp], input=rows, check=True)


if __name__ == "__main__":
    main()
