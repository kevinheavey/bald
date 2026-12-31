"""Exercise C record pointers and both selected variadic syscall signatures."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from gnu_boundary import rust_source
from measure import digest
from native_release import compiler
from research import bazel, failures, trial
from verified import TARGET, WORKSPACE, package, release_probe, tree_hash

REQUEST = "getrandom@0.4.3"
SOURCE = Path(__file__).with_suffix(".rs")
WORD = "&::core::sync::atomic::AtomicI32"
ALIAS = "syscall_rattle_va_1"
ARGS = [WORD, "i32", "i32"]
WAIT = ARGS + ["*const crate::timespec"]
RESULT = b"2 polls, 10 waits, 5 wakes\n"


def inputs(run):
    _, read = release_probe(run, REQUEST)
    entries = read("plan.json")["packages"]
    user, provider = entries["getrandom"], entries["libc"]
    units = [u for u in read("cargo-units.json")["units"] if u["target"]["kind"] == ["lib"]]
    original = {u["target"]["name"]: Path(u["target"]["src_path"]).parent for u in units}
    if (len(units) != 3 or set(entries) != {"libc", "getrandom", "cfg_if"} or entries.keys() != original.keys()
            or any(u["platform"] != TARGET or u["profile"]["name"] != "release"
                   or entries[u["target"]["name"]]["package_id"] != u["pkg_id"]
                   or entries[u["target"]["name"]]["features"] != u["features"] for u in units)
            or user["features"] or provider["features"] != ["default", "extra_traits", "std"]
            or not user["package_id"].endswith("#" + REQUEST)
            or read("probes.json")["libc"] != {"label": provider["label"], "mir": True,
                                             "stage": "native declarations"}):
        raise ValueError("review GNU consumer inputs")
    return boundary(entries, original)


def boundary(entries, original):
    """Check the same getrandom and libc boundary in a larger release client."""
    user, provider = entries["getrandom"], entries["libc"]
    stub = package(provider["label"], "libc")
    client = package(user["label"], "getrandom")
    interface = json.loads((stub / "foreign-bindings.json").read_bytes())
    rust_source(stub, interface)
    calls = json.loads((client / "foreign-calls.json").read_bytes())
    name = "getrandom"
    used = interface["consumers"][name]
    expected = {k: {**v, "original_sha256": tree_hash(original[k])} for k, v in entries.items()}
    exported = interface["declarations"]
    lib = Path(subprocess.check_output(["cc", "-print-file-name=libc.so.6"], text=True).strip())
    if (interface["target"] != TARGET or interface["runtime_sha256"] != digest(lib)
            or interface["original_sha256"] != expected["libc"]["original_sha256"]
            or interface["package_id"] != provider["package_id"] or interface["features"] != provider["features"]
            or interface["consumers"].keys() != {name} or used["uses"] != sorted(exported)
            or used["checks"]["original_sha256"] != expected[name]["original_sha256"]
            or [e["bindings"] for e in provider["transformations"] if "bindings" in e] != [interface]
            or calls["provider_label"] != provider["label"] or calls["consumer"] != name
            or calls["output_sha256"] != tree_hash(client / "src") or calls["checked"] != ["library", "test"]
            or {**calls, "consumer_label": user["label"]} not in user["transformations"]):
        raise ValueError("invalid declaration or caller evidence")
    site, = calls["sites"]
    control = calls["static_reborrows"]
    if (site["import"] != ALIAS or site["symbol"] != "syscall" or site["promoted"] != WAIT
            or control["library"] != control["tests"] or len(control["tests"]) != 2
            or len({(s["file"], s["byte"]) for s in control["tests"]}) != 2
            or any(s["argument"] != "&FD" or s["type"] != WORD for s in control["tests"])):
        raise ValueError("unexpected shared atomic controls")
    check_declarations(exported)
    return expected, provider["label"], stub


def check_declarations(items):
    for name, fields, width, align in [
        ("pollfd", [("fd", "i32", 0), ("events", "i16", 4), ("revents", "i16", 6)], 8, 4),
        ("timespec", [("tv_sec", "i64", 0), ("tv_nsec", "i64", 8)], 16, 8),
    ]:
        layout = [dict(field=k, type=t, offset=i) for k, t, i in fields]
        if items[name]["layout"] != dict(size=width, alignment=align, fields=layout):
            raise ValueError(f"changed record {name}")
    for name, args in (("syscall", ARGS), (ALIAS, WAIT)):
        variadic = items[name]["variadic"]
        link = '#[link_name = "syscall"] ' if name == ALIAS else ""
        params = ", ".join(f"v{i}: {t}" for i, t in enumerate(["i64", *args]))
        if (variadic["promoted"] != args or variadic["fixed"] != 1
                or variadic.get("link_name", name) != "syscall"
                or items[name]["item"] != f'unsafe extern "C" {{ {link}pub fn {name}({params}) -> i64; }}'):
            raise ValueError(f"unexpected promoted arguments to {name}")
    if items["poll"]["item"] != 'unsafe extern "C" { pub fn poll(v0: *mut crate::pollfd, v1: u64, v2: i32) -> i32; }':
        raise ValueError("changed poll signature")
    void = "*mut ::core::ffi::c_void"
    for name, signature in {
        "dlsym": f"(v0: {void}, v1: *const i8) -> {void}",
        "read": f"(v0: i32, v1: {void}, v2: usize) -> isize",
        "close": "(v0: i32) -> i32",
        "open": "(v0: *const i8, v1: i32) -> i32",
        "__errno_location": "() -> *mut i32",
    }.items():
        if items[name]["item"] != 'unsafe extern "C" { pub fn ' + name + signature + "; }":
            raise ValueError(f"changed {name} signature")
    if (items["RTLD_DEFAULT"]["item"] != f"pub const RTLD_DEFAULT: {void} = 0usize as {void};"
            or items["size_t"]["item"] != "pub type size_t = usize;"
            or items["ssize_t"]["item"] != "pub type ssize_t = isize;"):
        raise ValueError("changed loader or size types")
    headers = r"""
#define _GNU_SOURCE
#include <poll.h>
#include <fcntl.h>
#include <dlfcn.h>
#include <sys/random.h>
#include <time.h>
#include <unistd.h>
#include <stddef.h>
#include <errno.h>
#include <linux/futex.h>
#include <sys/syscall.h>
#include <limits.h>
_Static_assert(_Generic(&poll, int (*)(struct pollfd *, unsigned long, int): 1, default: 0), "poll");
_Static_assert(_Generic(&syscall, long (*)(long, ...): 1, default: 0), "syscall");
_Static_assert(_Generic(&dlsym, void *(*)(void *, const char *): 1, default: 0), "dlsym");
_Static_assert(_Generic(&getrandom, ssize_t (*)(void *, size_t, unsigned int): 1, default: 0), "getrandom");
_Static_assert(_Generic(&read, ssize_t (*)(int, void *, size_t): 1, default: 0), "read");
_Static_assert(_Generic(&close, int (*)(int): 1, default: 0), "close");
_Static_assert(_Generic(&open, int (*)(const char *, int, ...): 1, default: 0), "open");
_Static_assert(_Generic(&__errno_location, int *(*)(void): 1, default: 0), "errno");
_Static_assert(sizeof(size_t)==8 && sizeof(ssize_t)==8 && sizeof(unsigned int)==4, "sizes");
_Static_assert(CHAR_MIN<0 && RTLD_DEFAULT==(void *)0, "loader");
_Static_assert(((O_RDONLY | O_CLOEXEC) & (O_CREAT | O_TMPFILE))==0, "no open mode argument");
_Static_assert(sizeof(struct pollfd)==8 && _Alignof(struct pollfd)==4 && offsetof(struct pollfd,fd)==0 &&
    offsetof(struct pollfd,events)==4 && offsetof(struct pollfd,revents)==6, "pollfd");
_Static_assert(sizeof(struct timespec)==16 && _Alignof(struct timespec)==8 &&
    offsetof(struct timespec,tv_sec)==0 && offsetof(struct timespec,tv_nsec)==8, "timespec");
_Static_assert(sizeof(_Atomic int)==4 && _Alignof(_Atomic int)==4 && sizeof(long)==8, "word");
_Static_assert(POLLNVAL==32 && ETIMEDOUT==110, "errors");
"""
    for symbol in ["SYS_futex", "FUTEX_WAIT", "FUTEX_WAKE", "FUTEX_PRIVATE_FLAG", "POLLIN", "INT_MAX",
                   "EAGAIN", "EINTR", "ENOSYS", "EPERM", "O_CLOEXEC", "O_RDONLY"]:
        value = int(items[symbol]["item"].split(" = ")[1].removesuffix(";"))
        headers += f'_Static_assert({symbol} == {value}, "{symbol}");\n'
    subprocess.run(["cc", "-std=c11", "-Wall", "-Werror", "-x", "c", "-fsyntax-only", "-"],
                   input=headers.encode(), check=True)


def rattle(stage, lib, src):
    proof = bazel(lib, check=False)
    if proof.returncode or not (WORKSPACE / "bazel-bin" / lib[2:] / "libc.theorem").is_file():
        raise RuntimeError(proof.stderr[-2300:])
    folder = stage / "words"
    (folder / "src").mkdir(parents=True)
    (folder / "src/lib.rs").write_bytes(src)
    (folder / "BUILD.bazel").write_text(
        'load("//bazel:rules.bzl", "rattle_library")\n'
        'rattle_library(name="words", crate_edition="2024", const_eval=True, debug_assertions=False, '
        f'cc_deps=[], deps=["//library/std","{lib}"])\n')
    before = tree_hash(stage)
    label = f"//{stage.name}/words"
    strict = bazel(label, check=False)
    actions = failures(strict.stderr)
    diagnostics = re.findall(r"^error: a proved function uses \x60libc::[\w:]+::(\w+)\x60, which is foreign and unsafe$",
                             strict.stderr, re.M)
    if (not strict.returncode or before != tree_hash(stage) or set(actions) != {label + ":words"}
            or actions[label + ":words"]["errors"] != 4
            or sorted(diagnostics) != sorted(["syscall", ALIAS, "poll", "__errno_location"])):
        raise RuntimeError("review foreign contract obligations\n" + strict.stderr[-2300:])
    return trial(stage, "words", src, [lib], strict.stderr, before, checked=label, foreign=True)


def trace(lines):
    if lines and lines[0].startswith("poll([{fd=0, events=0}, {fd=1, events=0}, {fd=2, events=0}], 3, 0)"):
        lines = lines[1:]  # Rust runtime checks its standard descriptors before main.
    if (len(lines) != 17 or lines[0] != "poll([{fd=-1}, {fd=0, events=POLLIN}, {fd=2147483647, events=POLLIN}], "
            "3, 0) = 2 ([{fd=0, revents=POLLIN|POLLHUP}, {fd=2147483647, revents=POLLNVAL}])"
            or " ".join(lines[1].split()) != "poll(NULL, 0, 0) = 0 (Timeout)"):
        raise ValueError(f"unexpected poll trace {lines[:2]}")
    pointer = None
    for i, n in enumerate([-1, -(1 << 31), (1 << 31) - 1, 0, 12345]):
        for j, expected in enumerate((
            f"FUTEX_WAIT_PRIVATE, {~n & 0xffffffff}, NULL) = -1 EAGAIN",
            f"FUTEX_WAIT_PRIVATE, {n & 0xffffffff}, {{tv_sec=0, tv_nsec=0}}) = -1 ETIMEDOUT",
            "FUTEX_WAKE_PRIVATE, 2147483647) = 0",
        )):
            row = lines[2 + 3*i + j]
            call = re.fullmatch(r"futex\((0x[0-9a-f]+), (.+)", row)
            if not call or call[2].split(" (")[0] != expected:
                raise ValueError(f"unexpected futex call {row}")
            addr = int(call[1], 16)
            if not addr or addr % 4 or pointer is not None and pointer != addr:
                raise ValueError("unaligned or changed atomic address")
            pointer = addr


def main(run):
    expected, label, stub = inputs(run)
    args = compiler([REQUEST], ["libc"], expected=expected)
    src = SOURCE.read_bytes()
    with tempfile.TemporaryDirectory() as temp, tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="words_") as trial_dir:
        tmp = Path(temp)
        programs = {k: tmp / k for k in ("cargo", "projected")}
        direct = tmp / "original.rs"
        direct.write_bytes(src.replace(ALIAS.encode(), b"syscall"))
        subprocess.run([*args, direct, "-o", programs["cargo"]], check=True)
        lib = tmp / "liblibc.rlib"
        rust = [args[0], "--target", TARGET, "-O", "-Clto=thin"]
        subprocess.run([*rust, "--edition=2021", "--crate-type=lib", "--crate-name=libc",
                        "-Anon_camel_case_types", stub / "rust/lib.rs", "-o", lib], check=True)
        subprocess.run([*rust, "--edition=2024", "--extern", f"libc={lib}", SOURCE, "-o", programs["projected"]], check=True)
        programs["rattle"] = rattle(Path(trial_dir), label, src)
        for _ in range(2):
            for key, exe in programs.items():
                r, w = os.pipe()
                with os.fdopen(w, "wb") as feed:
                    feed.write(b"ready")
                log = tmp / f"{key}.log"
                with os.fdopen(r, "rb") as ready:
                    proc = subprocess.run(["strace", "-qq", "-e", "trace=poll,ppoll,futex", "-o", log, exe],
                                          stdin=ready, capture_output=True, timeout=15, check=True)
                if proc.stderr or proc.stdout != RESULT:
                    raise ValueError(f"{key} returned {proc.stdout!r}, {proc.stderr[:120]!r}")
                trace(log.read_text().splitlines())
        if inputs(run) != (expected, label, stub) or src != SOURCE.read_bytes():
            raise ValueError("changed GNU call inputs")
        print("matched GNU headers and all 17 calls twice on Cargo, projected Rust and UNPROVED Rattle")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
