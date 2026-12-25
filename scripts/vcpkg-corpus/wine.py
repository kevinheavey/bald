"""Run what two linkers made of the same links under Wine, and compare. The programs are untrusted: they see no network, no files of
the user's and no environment."""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys

from corpus_store import fresh

HERE = Path(__file__).resolve().parent
SECONDS = 60
# The exit code of regsvr32 if a DLL is loaded and cannot be registered, which most cannot.
LOADED = 4
# What a sandbox needs of the machine: Wine and Python.
SYSTEM = ("/usr", "/lib", "/lib64", "/lib32", "/bin", "/sbin", "/etc/alternatives", "/etc/ld.so.cache", "/etc/ld.so.conf", "/etc/ld.so.conf.d", "/etc/fonts")


def sandbox(place, command):
    binds = []
    for path in map(Path, SYSTEM):
        if path.is_symlink():
            binds += ["--symlink", os.readlink(path), path]
        elif path.exists():
            binds += ["--ro-bind", path, path]
    return ["bwrap", "--unshare-all", "--die-with-parent", "--new-session", "--clearenv", "--cap-drop", "ALL", "--uid", "1000", "--gid", "1000",
            "--hostname", "corpus", *binds, "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp", "--ro-bind", HERE/"wine.py", "/tmp/wine.py",
            "--ro-bind", HERE.parent/"corpus_store.py", "/tmp/corpus_store.py", "--bind", place, "/corpus", "--chdir", "/corpus", "--setenv", "PATH", "/usr/bin:/bin", "--setenv", "HOME", "/corpus/home",
            "--setenv", "WINEPREFIX", "/corpus/home/wine", "--setenv", "WINEDEBUG", "-all", "--setenv", "WINEDLLOVERRIDES", "mscoree,mshtml=;winemenubuilder.exe=d",
            "--setenv", "LC_ALL", "C.UTF-8", *command]


def one(command, cwd, path):
    """The exit code and output of a program, whose own children end with it."""
    process = subprocess.Popen(["wine", *command], cwd=cwd, env={**os.environ, "WINEPATH": path}, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, start_new_session=True)
    try:
        out = process.communicate(timeout=SECONDS)[0]
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        return ["timeout", ""]
    return [process.returncode, out[:100000].decode("latin-1")]


def inside():
    """In the sandbox: run all of `jobs.json`, which are (number, command, directory), and write their results."""
    jobs = json.loads(Path("jobs.json").read_text())
    # The first start sets Wine up.
    if subprocess.run(["wineboot"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=300).returncode:
        sys.exit("Wine does not start")
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        results = list(pool.map(lambda job: [job[0], *one(job[1], job[2], r"Z:\corpus\dlls")], jobs))
    Path("results.json").write_text(json.dumps(results))
    # Waits until Wine has written its registry.
    subprocess.run(["wineserver", "-k"])
    subprocess.run(["wineserver", "-w"])


def start(place, jobs):
    (place/"jobs.json").write_text(json.dumps(jobs))
    done = subprocess.run(sandbox(place, ["python3", "/tmp/wine.py"]), stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if done.returncode:
        raise SystemExit(f"Wine in its sandbox failed: {done.stdout.decode(errors='replace')[-2000:]}")
    return json.loads((place/"results.json").read_text())


def run_side(place, files):
    """Run one linker's files: {(unit, link): path}. Returns {(unit, link, how): (exit code, output)}."""
    fresh(place)
    for name in ("dlls", "files"):
        (place/name).mkdir()
    # Setting Wine up takes longer than most runs, so each side gets a copy of one that has run nothing.
    clean = place.with_name("wine-clean")
    if not (clean/"done").exists():
        (fresh(clean)/"home").mkdir()
        start(clean, [])
        (clean/"done").touch()
    subprocess.run(["cp", "-a", "--reflink=auto", clean/"home", place/"home"], check=True)
    keys, jobs = [], []
    for number, ((unit, link), path) in enumerate(sorted(files.items())):
        own = place/"files"/str(number)
        own.mkdir()
        os.link(path, own/path.name)
        if path.suffix.lower() == ".dll":
            # The DLLs of other ports are found by the search path, as after an installation.
            (place/"dlls"/path.name).unlink(missing_ok=True)
            os.link(path, place/"dlls"/path.name)
            runs = {"load": ["regsvr32", "/s", rf"Z:\corpus\files\{number}\{path.name}"]}
        else:
            runs = {option: [f"./{path.name}", option] for option in ("--version", "--help")}
        for how, command in runs.items():
            jobs.append((len(keys), command, f"/corpus/files/{number}"))
            keys.append((unit, link, how))
    results = {keys[number]: (code, out) for number, code, out in start(place, jobs)}
    fresh(place).rmdir()
    return results


def plain(result):
    """A result without what can change from run to run: addresses and times."""
    code, out = result
    return code, re.sub(r"0x[0-9a-fA-F]+|\d\d?:\d\d(:\d\d)?", "#", out)


def compare(work, ours, theirs):
    """Run both linkers' files. Returns the differences, the number of runs that worked with both, and those that failed with both."""
    both = {key for key in ours if key in theirs}
    first = [run_side(work/"wine", {key: files[key] for key in both}) for files in (ours, theirs)]
    changed = {key[:2] for key in first[0] if plain(first[0][key]) != plain(first[1][key])}
    if changed:
        # A second time, as a program can give another result by itself.
        again = [run_side(work/"wine", {key: files[key] for key in changed}) for files in (ours, theirs)]
        changed = {key for key in again[0] if not {plain(side[key]) for side in (first[0], again[0])} & {plain(side[key]) for side in (first[1], again[1])}}
    works = {key for key, (code, _) in first[1].items() if key not in changed and code == (LOADED if key[2] == "load" else 0)}
    return ([(*key, first[0][key], first[1][key]) for key in sorted(changed)], len(works),
            [(*key, first[1][key]) for key in sorted(first[1].keys()-changed-works)])


if __name__ == "__main__":
    inside()
