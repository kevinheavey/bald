#!/usr/bin/env python3
"""Build vcpkg ports with link.exe and with Bald, and compare the results. See README.md.

Only for a disposable Windows machine: it replaces every link.exe of Visual Studio.
Needs a developer prompt for the target, and nothing but Python's standard library.
"""

import argparse
import ctypes
from concurrent.futures import ProcessPoolExecutor
from difflib import unified_diff
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import time
import tomllib
import traceback
import urllib.request
import uuid

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import c2_object
import facts
import licences

VCPKG = "5d4a3dc90c0b3773f3bac81bf41297b54328f471"  # 2026.10.16
VCPKG_SHA256 = "9365b35cbe83eec3ab3a02f3facafeb7270149e5db663b420912edb01a2b4440"
# triplet: architecture, C runtime, libraries, more lines
TRIPLETS = {
    "x64-dynamic": ("x64", "dynamic", "dynamic", ""),
    "x64-static": ("x64", "static", "static", ""),
    "x64-ltcg": ("x64", "dynamic", "dynamic", 'set(VCPKG_BUILD_TYPE release)\nset(VCPKG_C_FLAGS_RELEASE "/GL")\n'
                 'set(VCPKG_CXX_FLAGS_RELEASE "/GL")\nset(VCPKG_LINKER_FLAGS_RELEASE "/LTCG")\n'),
    "x86-dynamic": ("x86", "dynamic", "dynamic", ""),
    "arm64-dynamic": ("arm64", "dynamic", "dynamic", ""),
}
# For static libraries, which do not name what they need of Windows.
SYSTEM = ("kernel32 user32 gdi32 advapi32 shell32 ole32 oleaut32 uuid ws2_32 crypt32 bcrypt ncrypt secur32 iphlpapi "
          "shlwapi version winmm psapi userenv dbghelp rpcrt4 comdlg32 comctl32 imm32 setupapi normaliz wldap32").split()
IMAGES = (".exe", ".dll", ".pyd", ".node", ".ocx")


def environment():
    """The environment without what a job could give to code that it does not trust."""
    return {k: v for k, v in os.environ.items() if not re.match(r"(GITHUB|ACTIONS|RUNNER|INPUT)_|.*(TOKEN|SECRET)", k, re.I)}


def run(command, where=None, timeout=600, env=None, log=None):
    """The exit code and output. A timeout is code -1. The whole process tree ends with it."""
    process = subprocess.Popen([str(c) for c in command], cwd=where, env=env or environment(), stdin=subprocess.DEVNULL,
                               stdout=log or subprocess.PIPE, stderr=subprocess.STDOUT)
    try:
        out = process.communicate(timeout=timeout)[0]
        return process.returncode, (out or b"").decode("utf-8", "replace")
    except subprocess.TimeoutExpired:
        subprocess.run(["taskkill", "/F", "/T", "/PID", str(process.pid)], capture_output=True)
        out = process.communicate()[0]
        return -1, (out or b"").decode("utf-8", "replace")


def sha256(path):
    with open(path, "rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=1, sort_keys=True) + "\n", encoding="utf-8")


def remove(path):
    subprocess.run(["cmd", "/c", "rmdir", "/s", "/q", str(path)], capture_output=True) if path.is_dir() else None


class Shim:
    """Every link.exe of Visual Studio, replaced."""

    def __init__(self, work, bald, lld):
        self.log = {mode: work / f"log-{mode}" for mode in ("link", "bald")}
        self.tools = work / "tools"
        for name, source in (("bald", bald), ("lld", lld)):
            (self.tools / name).mkdir(parents=True, exist_ok=True)
            shutil.copy2(source, self.tools / name / "lld-link.exe")
        shim = self.tools / "shim.exe"
        code, out = run(["rustc", "--edition", "2024", "-O", "-Ctarget-feature=+crt-static", HERE / "shim.rs", "-o", shim],
                        env=dict(os.environ))
        if code:
            raise SystemExit(out)
        self.places = []
        for top in ("C:/Program Files/Microsoft Visual Studio", "C:/Program Files (x86)/Microsoft Visual Studio"):
            for link in Path(top).glob("*/*/VC/Tools/MSVC/*/bin/Host*/*/link.exe"):
                real = link.with_name("link-real.exe")
                if not real.exists():
                    link.rename(real)
                shutil.copyfile(shim, link)
                self.places.append(link)
        if not self.places:
            raise SystemExit("No link.exe of Visual Studio found")
        print(f"replaced {len(self.places)} copies of link.exe", flush=True)

    def use(self, mode):
        self.mode = mode
        self.log[mode].mkdir(exist_ok=True)
        for link in self.places:
            link.with_name("shim.cfg").write_text(
                f"mode={mode}\nbald={self.tools / 'bald/lld-link.exe'}\nlld={self.tools / 'lld/lld-link.exe'}\n"
                f"log={self.log[mode]}\n", encoding="utf-8")

    def records(self, mode):
        for place in sorted(self.log[mode].iterdir()):
            if (place / "done").exists():
                yield place, json.loads((place / "record.json").read_text(encoding="utf-8"))

    def control(self, work):
        """Show on a program that both modes do what they say, or stop."""
        where = work / "control"
        where.mkdir(exist_ok=True)
        (where / "a.c").write_text("int main(void) { return 0; }\n")
        for mode in ("link", "bald"):
            self.use(mode)
            code, out = run(["cl", "/nologo", "/MD", "a.c", f"/Fe:{mode}.exe"], where)
            if code or run([where / f"{mode}.exe"])[0]:
                raise SystemExit(f"{mode}: the control program failed\n{out}")
            if facts.rich((where / f"{mode}.exe").read_bytes()) != (mode == "link"):
                raise SystemExit(f"{mode}: the control program is from the wrong linker")
            if len(list(self.records(mode))) != 1:
                raise SystemExit(f"{mode}: the shim did not record the control program")
            remove(self.log[mode])


def fetch_vcpkg(work, triplet):
    root = work / f"vcpkg-{VCPKG}"
    if not root.exists():
        archive = work / "vcpkg.tar.gz"
        urllib.request.urlretrieve(f"https://github.com/microsoft/vcpkg/archive/{VCPKG}.tar.gz", archive)
        if sha256(archive) != VCPKG_SHA256:
            raise SystemExit("vcpkg's archive has another digest")
        with tarfile.open(archive) as tar:
            tar.extractall(work, filter="data")
        code, out = run(["cmd", "/c", "bootstrap-vcpkg.bat", "-disableMetrics"], root)
        if code:
            raise SystemExit(out)
    overlay = work / "triplets"
    overlay.mkdir(exist_ok=True)
    for name, (machine, crt, libraries, more) in TRIPLETS.items():
        (overlay / f"{name}.cmake").write_text(
            f"set(VCPKG_TARGET_ARCHITECTURE {machine})\nset(VCPKG_CRT_LINKAGE {crt})\nset(VCPKG_LIBRARY_LINKAGE {libraries})\n"
            f'set(VCPKG_PLATFORM_TOOLSET v143)\nset(VCPKG_PLATFORM_TOOLSET_VERSION "{os.environ["VCToolsVersion"]}")\n{more}')
    return root


class Build:
    def __init__(self, options):
        self.work, self.triplet = options.work.resolve(), options.triplet
        self.work.mkdir(parents=True, exist_ok=True)
        self.options, self.results = options, options.results.resolve()
        self.suites = tomllib.loads((HERE / "suites.toml").read_text())
        self.capture = options.capture and options.capture.resolve()
        self.shim = Shim(self.work, options.bald, options.lld)
        self.shim.control(self.work)
        self.root = fetch_vcpkg(self.work, self.triplet)
        self.host = self.triplet if TRIPLETS[self.triplet][0] != "x86" else "x64-dynamic"
        self.key = {
            "schema": 1, "vcpkg": VCPKG, "triplet": self.triplet, "toolset": os.environ["VCToolsVersion"],
            "sdk": os.environ["WindowsSDKVersion"].rstrip("\\"), "bald": options.commit, "bald_sha256": sha256(options.bald),
            "lld": run([self.shim.tools / "lld/lld-link.exe", "--version"])[1].strip(),
        }
        self.pool = ProcessPoolExecutor(max_workers=os.cpu_count())
        machine = TRIPLETS[self.triplet][0]
        self.shim.use("link")
        code, out = run(["cl", "/nologo", "/O2", "/MT", HERE / "load.c", f"/Fe:{self.work / 'load.exe'}"], self.work / "control")
        if code:
            raise SystemExit(out)
        self.runs = machine != "arm64" or os.environ["PROCESSOR_ARCHITECTURE"] == "ARM64"
        remove(self.shim.log["link"])

    def installed(self, mode, triplet=None):
        return self.work / mode / "installed" / (triplet or self.triplet)

    def vcpkg(self, mode, port):
        """Build a port and what it needs, all from source, with one linker."""
        self.shim.use(mode)
        top, name = self.work / mode, re.sub(r"\W+", "-", port).strip("-")
        text = self.results / "logs" / f"{name}-{mode}.txt"
        text.parent.mkdir(parents=True, exist_ok=True)
        env = {**environment(), "VCPKG_ROOT": str(self.root), "VCPKG_DISABLE_METRICS": "1",
               "VCPKG_DEFAULT_HOST_TRIPLET": self.host}
        if mode == "link":
            # MSBuild deletes what its tracker wrote about each process of a link. The two that the shim adds confuse it.
            env.update({"TrackFileAccess": "false", "VCPKG_KEEP_ENV_VARS": "TrackFileAccess"})
        started = time.monotonic()
        with text.open("wb") as log:
            code, _ = run([self.root / "vcpkg.exe", "install", f"{port}:{self.triplet}", "--classic", "--no-binarycaching", "--recurse",
                           f"--overlay-triplets={self.work / 'triplets'}", f"--x-buildtrees-root={top / 'buildtrees'}",
                           f"--x-packages-root={top / 'packages'}", f"--x-install-root={top / 'installed'}",
                           f"--downloads-root={self.work / 'downloads'}", "--clean-packages-after-build"],
                          self.root, 5400, env, log)
        return code, round(time.monotonic()-started), text

    def probe(self, name):
        """Run a script of probes/, which says itself what it found."""
        where = self.results / f"probe-{name}"
        where.mkdir(parents=True)
        real = Path(shutil.which("cl")).with_name("link-real.exe")
        env = dict(environment(), REAL_LINK=str(real), BALD=str(self.shim.tools / "bald/lld-link.exe"),
                   LLD=str(self.shim.tools / "lld/lld-link.exe"))
        code, out = run([sys.executable, "-u", HERE / f"probes/{name}.py"], where, env=env)
        return {"port": f"probe:{name}", "status": "failed" if code else "ok", "problems": [], "notes": out.splitlines()}

    def port(self, port):
        name = re.split(r"[\[:]", port)[0]
        result = {"port": port, "key": self.key, "problems": [], "notes": []}
        bad = lambda kind, about, rows=(): result["problems"].append({"kind": kind, "about": str(about), "rows": list(rows)[:60 if kind == "C2's object" else 20]})
        for mode in ("link", "bald"):
            code, seconds, log = self.vcpkg(mode, port)
            result[mode] = {"code": code, "seconds": seconds}
            if code:
                tail = log.read_text(encoding="utf-8", errors="replace").splitlines()[-40:]
                self.keep_logs(mode, name)
                if mode == "link":
                    result["status"] = "no reference"
                    result["notes"] += tail
                    return result
                bad("build", "the build fails with Bald only", tail)
        self.links(name, result, bad)
        self.proof(result, bad)
        if not result["bald"]["code"]:
            self.trees(name, result, bad)
            if self.runs:
                self.programs(name, result, bad)
                if name in self.suites and self.options.suites:
                    self.suite(name, self.suites[name], result, bad)
        result["status"] = "problems" if result["problems"] else "ok"
        for mode in ("link", "bald"):
            remove(self.work / mode / "buildtrees")
            remove(self.shim.log[mode])
        return result

    def keep_logs(self, mode, name):
        for log in (self.work / mode / "buildtrees").glob("*/*.log"):
            if log.stat().st_size < 2_000_000:
                into = self.results / "logs" / f"{name}-{mode}" / log.parent.name
                into.mkdir(parents=True, exist_ok=True)
                shutil.copy2(log, into)

    def links(self, name, result, bad):
        """Compare each link that link.exe did with Bald's and LLD's of the same inputs."""
        records = list(self.shim.records("link"))
        self.licences(result)
        jobs = [self.pool.submit(compare_link, place, record, self.free(record) and self.capture / name, self.work, self.closed)
                for place, record in records]
        kinds = {"links": 0, "tests of the build system": 0}
        notes, seconds = [], {"link": 0, "bald": 0, "lld": 0}
        for (place, record), job in zip(records, jobs):
            kinds["tests of the build system" if record["probe"] else "links"] += 1
            try:
                found = job.result()
            except Exception:  # Of an image that this script cannot read. The other links still count.
                found = [("not compared", f"{Path(record['output']).name} ({place.name})", traceback.format_exc().splitlines()[-12:])]
            for kind, about, rows in found:
                if kind.startswith("note"):
                    notes.append({"kind": kind, "about": about, "rows": rows[:20]})
                else:
                    bad(kind, about, rows)
                    keep = self.results / "links" / name / place.name
                    # C2's object is of the package's code only, and as public as its objects may be.
                    drop = ("inputs.tar", "inputs") if self.free(record) else ("inputs.tar", "inputs", "c2")
                    kept = [f for f in place.rglob("*") if f.is_file() and not {*drop, "c2"} & set(f.relative_to(place).parts)]
                    if sum(f.stat().st_size for f in kept) < 100_000_000:
                        shutil.copytree(place, keep, ignore=shutil.ignore_patterns(*drop), dirs_exist_ok=True)
            if not record["probe"] and not record["status"]:
                for linker, field in (("link", "seconds"), ("bald", "bald_seconds"), ("lld", "lld_seconds")):
                    seconds[linker] += record[field]
        result["shadow"] = {**kinds, "seconds": {k: round(v, 2) for k, v in seconds.items()}}
        result["notes"] += notes

    def free(self, record):
        """Whether to keep a link's inputs. Artifacts are public, and some licences ask for the source beside objects."""
        port = re.search(r"\\buildtrees\\([^\\]+)\\", record["output"])
        return bool(self.capture and port and (self.root / "ports" / port[1] / "vcpkg.json").is_file() and port[1] not in self.closed)

    def licences(self, result):
        """Find the ports in link.exe's build whose files must not be kept. For those that name no licence, licences.toml decides."""
        self.closed, features = set(), installed_features(self.work / "link/installed/vcpkg", self.triplet)
        for about in (self.root / "ports").glob("*/vcpkg.json"):
            manifest, port = json.loads(about.read_text(encoding="utf-8")), about.parent.name
            if manifest.get("license"):
                if not licences.licence_is_free(manifest["license"]):
                    self.closed.add(port)
                continue
            self.closed.add(port)
            text = self.installed("link") / "share" / port / "copyright"
            if port not in features or not text.is_file():
                continue
            text, version = text.read_bytes(), licences.version_of(manifest)
            if licences.reviewed(port, version, text, features[port]):
                self.closed.remove(port)
                if self.capture:
                    (self.capture / "copyright").mkdir(parents=True, exist_ok=True)
                    (self.capture / "copyright" / port).write_bytes(text)
            else:
                result["notes"].append({"kind": "note: no licence named", "about": f"{port} {version}, not as licences.toml has it", "rows": [
                    f"copyright {hashlib.sha256(text).hexdigest()}", f"features {', '.join(sorted(features[port]))}"]})

    def proof(self, result, bad):
        """Bald did the links of the second build: by the shim's records, and by the images themselves."""
        records = {mode: [r for _, r in self.shim.records(mode)] for mode in ("link", "bald")}
        made = {mode: sum(not r["status"] for r in rows) for mode, rows in records.items()}
        result["linked"] = made
        if made["link"] and not made["bald"]:
            bad("not Bald", f"link.exe made {made['link']} files, Bald none")
        if any(r["mode"] != "bald" for r in records["bald"]):
            bad("not Bald", "another linker ran")
        counted = 0
        for tree in ("installed", "buildtrees"):
            top = self.work / "bald" / tree
            for path in top.rglob("*"):
                if path.suffix.lower() not in IMAGES or not path.is_file():
                    continue
                data = path.read_bytes()
                if data[:2] != b"MZ":
                    continue
                if not facts.rich(data):
                    counted += 1
                    continue
                # Shipped with the sources: the same file is in the other build.
                twin = self.work / "link" / tree / path.relative_to(top)
                if twin.is_file() and twin.read_bytes() == data:
                    result.setdefault("prebuilt", []).append(path.name)
                else:
                    bad("not Bald", f"{path} is from link.exe")
        result["images without a Rich header"] = counted
        if made["bald"] and not counted:
            bad("not Bald", "no image of Bald's was found")

    def trees(self, name, result, bad):
        """Compare what the two builds installed."""
        # Ports that only help to build others have no links, and the second build may find them there already.
        lists = {mode: {f for f in self.files(mode, name) if not re.search(r"/share/vcpkg-", str(f).replace("\\", "/"))}
                 for mode in ("link", "bald")}
        if missing := lists["link"]-lists["bald"]:
            bad("installed", "files that only link.exe's build has", sorted(missing))
        if more := lists["bald"]-lists["link"]:
            bad("installed", "files that only Bald's build has", sorted(more))
        jobs = []
        for file in sorted(lists["link"] & lists["bald"]):
            one, two = (self.work / mode / "installed" / file for mode in ("link", "bald"))
            if one.suffix.lower() in (*IMAGES, ".lib"):
                jobs.append((file, self.pool.submit(compare_files, one, two)))
        for file, job in jobs:
            for kind, rows in job.result():
                bad(kind, f"installed {file}", rows)
        result["compared files"] = len(jobs)

    def files(self, mode, name):
        """The files of a port, and of those that it needed."""
        found = set()
        for path in (self.work / mode / "installed/vcpkg/info").glob("*.list"):
            if self.fresh(mode, path) or path.name.startswith(f"{name}_"):
                found |= {row for row in path.read_text(encoding="utf-8").splitlines() if not row.endswith("/")}
        return found

    def fresh(self, mode, path):
        seen = self.__dict__.setdefault("seen", {"link": set(), "bald": set()})[mode]
        new = path.name not in seen
        seen.add(path.name)
        return new

    def programs(self, name, result, bad):
        """Load the DLLs, start the tools, and build and run a small program."""
        shown = {}
        for mode in ("link", "bald"):
            self.shim.use(mode)
            top, rows = self.installed(mode), {}
            env = {**environment(), "QT_HASH_SEED": "0"}  # Else the lists of Qt's tools have another order on every run.
            for part in ("bin", "debug/bin"):
                # Without those of a port that failed with Bald, which has been said.
                other = self.installed("bald" if mode == "link" else "link") / part
                if dlls := sorted(p for p in (top / part).glob("*.dll") if (other / p.name).exists()):
                    code, out = run([self.work / "load.exe", *dlls], env={**env, "PATH": f"{top / part};{env['PATH']}"})
                    rows[f"load {part}"] = [code, out.replace(str(top), "TOP")]
            scratch = self.work / mode / "scratch"
            scratch.mkdir(exist_ok=True)
            env["PATH"] = f"{top / 'bin'};{env['PATH']}"
            listed = [self.work / mode / "installed" / f for f in self.files(mode, name)]
            for tool in sorted(p for p in listed if p.suffix.lower() == ".exe" and "debug" not in p.parts):
                for flag in ("--version", "--help"):
                    try:
                        code, out = run([tool, flag], scratch, 20, env)
                    except OSError as error:  # A tool for another machine (mimalloc's minject-arm64.exe).
                        code, out = error.winerror, "Windows does not start it"
                    # GLib's messages name the process and the time.
                    for place in (str(self.work / mode), (self.work / mode).as_posix()):
                        out = out.replace(place, "TOP")
                    out = re.sub(r"\.exe:\d+\)|\b\d\d:\d\d:\d\d\.\d+", "*", out)
                    rows[f"{tool.name} {flag}"] = [code, out]
            if smoke := next((p for p in (HERE / "smoke").glob(f"{name}.c*")), None):
                rows["smoke"] = self.smoke(smoke, mode, env)
            shown[mode] = rows
        for what in shown["link"]:
            one, two = shown["link"][what], shown["bald"].get(what)
            if one != two:
                bad("runs differently", what, [f"{one[0]} -> {two and two[0]}",
                                               *unified_diff(one[1].splitlines(), (two or [0, ""])[1].splitlines(), lineterm="", n=0)])
        result["programs"] = {what: rows[0] for what, rows in shown["bald"].items()}
        smoke = shown["bald"].get("smoke")
        if smoke and smoke[0]:
            bad("smoke", "the small program fails with both linkers" if shown["link"]["smoke"][0] else "the small program fails", smoke[1].splitlines())

    def suite(self, name, about, result, bad):
        """Run a port's own tests. Its objects are compiled once, and only the links repeated with Bald."""
        sources = [p.parent for p in (self.work / "link/buildtrees" / name / "src").glob("*/CMakeLists.txt")]
        top = self.work / "suite"
        remove(top)
        if folder := about.get("folder"):
            sources = [p for p in (self.work / "link/buildtrees" / name / "src").glob(f"*/{folder}") if p.is_dir()]
        if len(sources) != 1:
            result["suite"] = f"{len(sources)} source directories"
            return
        shared = "ON" if TRIPLETS[self.triplet][2] == "dynamic" else "OFF"
        if shared == "ON" and about.get("static"):
            result["suite"] = "only for static libraries"
            return
        runtime = "MultiThreaded" + ("DLL" if TRIPLETS[self.triplet][1] == "dynamic" else "")
        env = {**environment(), "CTEST_OUTPUT_ON_FAILURE": "1"}
        env["PATH"] = f"{top / 'bin'};{self.installed('link') / 'bin'};{env['PATH']}"
        commands = [
            ["cmake", "-G", "Ninja", "-S", sources[0], "-B", top, "-DCMAKE_BUILD_TYPE=RelWithDebInfo", "-DCMAKE_C_COMPILER=cl",
             "-DCMAKE_CXX_COMPILER=cl", f"-DBUILD_SHARED_LIBS={shared}", f"-DCMAKE_MSVC_RUNTIME_LIBRARY={runtime}",
             f"-DCMAKE_PREFIX_PATH={self.installed('link')}", "-DCMAKE_POLICY_DEFAULT_CMP0091=NEW", "-DCMAKE_POLICY_VERSION_MINIMUM=3.5",
             f"-DCMAKE_RUNTIME_OUTPUT_DIRECTORY={top / 'bin'}", *(f"-D{o}" for o in about["options"])],
            ["cmake", "--build", top],
        ]
        told = {}
        for mode in ("link", "bald"):
            self.shim.use(mode)
            with (self.results / "logs" / f"{name}-suite-{mode}.txt").open("wb") as log:
                for command in commands if mode == "link" else commands[1:]:
                    if run(command, self.work, 2400, env, log)[0]:
                        if mode == "link":
                            result["suite"] = "does not build with link.exe"
                            return
                        bad("suite", "the tests do not build with Bald", log_tail(log.name))
                        return
                    shipped = {p.read_bytes() for p in linked(sources[0])} if mode == "bald" else ()
                    if mode == "bald" and (left := [p.name for p in linked(top) if facts.rich(data := p.read_bytes()) and data not in shipped]):
                        bad("not Bald", "tests linked by link.exe", left)
                report = top / "report.xml"
                report.unlink(missing_ok=True)
                skip = ["-E", about["skip"]] if "skip" in about else []
                run(["ctest", "--test-dir", top, "--output-junit", report, "--timeout", "120", "-j", "2", *skip], top, 2400, env, log)
            told[mode] = outcomes(report)
            if "fail" in told[mode].values():
                # Tests of OpenEXR that run at the same time take the same directory.
                with (self.results / "logs" / f"{name}-suite-{mode}.txt").open("ab") as log:
                    run(["ctest", "--test-dir", top, "--rerun-failed", "--output-junit", report, "--timeout", "120", *skip], top, 1200, env, log)
                told[mode].update(outcomes(report))
            if "run" not in told[mode].values() and mode == "link":
                result["suite"] = f"none of {len(told[mode])} pass with link.exe"
                return
            if mode == "link":
                result["suite links"] = 0
                for path in linked(top):
                    result["suite links"] += 1
                    path.unlink()
        result["suite"] = {mode: f"{sum(v == 'run' for v in rows.values())} of {len(rows)} pass" for mode, rows in told.items()}
        if changed := [f"{t}: {v} -> {told['bald'].get(t)}" for t, v in told["link"].items() if v == "run" != told["bald"].get(t)]:
            bad("suite", "tests that fail with Bald only", [*changed, *log_tail(self.results / "logs" / f"{name}-suite-bald.txt")])

    def smoke(self, source, mode, env):
        top, where = self.installed(mode), self.work / mode / "smoke"
        remove(where)
        where.mkdir()
        crt = "/MT" if TRIPLETS[self.triplet][1] == "static" else "/MD"
        libraries = [f"/defaultlib:{p.name}" for p in sorted((top / "lib").glob("*.lib"))]
        code, out = run(["cl", "/nologo", "/O2", "/Z7", crt, "/EHsc", "/std:c++20", "/utf-8", "/wd5105", f"/I{top / 'include'}",
                         *(f"/I{top / other}" for other in ("include/libxml2", "include/glib-2.0", "lib/glib-2.0/include")), source,
                         "/Fe:smoke.exe", "/link", "/debug", "/incremental:no", "/opt:ref,icf", f"/libpath:{top / 'lib'}", *libraries,
                         *(f"{s}.lib" for s in SYSTEM)], where)
        if code:
            return [code, out]
        return list(run([where / "smoke.exe"], where, 60, env))


def linked(top):
    return [p for p in top.rglob("*") if p.suffix.lower() in IMAGES and p.is_file()]


def log_tail(path):
    return Path(path).read_text(encoding="utf-8", errors="replace").splitlines()[-18:]


def outcomes(report):
    """Each test's result in CTest's own words: run, fail, notrun or disabled."""
    import xml.etree.ElementTree as tree
    return {t.get("name"): t.get("status") for t in tree.parse(report).iter("testcase")} if report.exists() else {}


def compare_files(one, two):
    """Problems of an image or import library against link.exe's."""
    if one.suffix.lower() == ".lib":
        a, b = facts.import_library(one), facts.import_library(two)
        if a is None and b is None:
            return []
        rows = facts.difference(facts.rebuilt({"import library": a or []}), facts.rebuilt({"import library": b or []}), 20)
        return [("import library", row["rows"]) for row in rows]
    if two.read_bytes()[:2] != b"MZ":
        return []
    found = [("broken image", problems)] if (problems := facts.broken(two)) and not facts.broken(one) else []
    for row in facts.difference(facts.rebuilt(facts.image(one)), facts.rebuilt(facts.image(two))):
        if row["what"] not in facts.LAYOUT:
            found.append((row["what"], row["rows"]))
    return found


# The class of an anonymous object that /GL makes: only Microsoft's C2 can turn it into code.
LTCG = uuid.UUID("0cb3fe38-d9a5-4dab-ac9b-d6b6222653c2").bytes_le


def installed_features(vcpkg, triplet):
    """The features of each port that vcpkg's records have as installed."""
    found = {}
    for path in (vcpkg / "status", *sorted((vcpkg / "updates").glob("*"))):
        if path.is_file():
            for text in re.split(r"\r?\n\r?\n", path.read_text(encoding="utf-8")):
                row = dict(re.findall(r"^(\w[\w-]*): *(.*?)\r?$", text, re.M))
                if row.get("Status") == "install ok installed" and row.get("Architecture") == triplet:
                    found.setdefault(row["Package"], set()).add(row.get("Feature", "core"))
    return found


def compare_link(place, record, capture, work, closed):
    """(kind, about, rows) for each difference of one recorded link. A kind that starts with "note" is no fault."""
    about, found = f"{Path(record['output']).name} ({place.name})", []
    said = lambda who: (place / f"{who}.txt").read_text(encoding="utf-8", errors="replace").splitlines()[:20]
    if record["status"]:
        if record["bald_status"] == 0:
            found.append(("note: accepted", about, [f"link.exe refuses this with {record['status']}", *record["arguments"][:20]]))
        return found
    refused = record.get("lld_status")
    if record["bald_status"]:
        found.append(("refused", about, [f"Bald {record['bald_status']}, LLD {refused}", *said("bald")]))
        if (made := place / "c2/c2.iobj").exists():
            for name in sorted(set(re.findall(r"`([^`]+)`", " ".join(said("bald"))))):
                found.append(("C2's object", about, c2_object.around(made, name)))
        elif (place / "c2.txt").exists():
            found.append(("C2's object", f"{about}: link.exe did not keep it", said("c2")))
        return found
    if record["probe"]:
        return found
    plain = lambda who: [re.sub(r"^(bald|lld-link): ", "", row) for row in said(who)]
    if warned := [row for row in plain("bald") if row not in plain("lld")]:
        found.append(("note: Bald says", about, warned))
    name = Path(record["output"]).name
    linkers = ["link", "bald", *([] if refused else ["lld"])]
    seen = {who: read_output(place, who, name) for who in linkers}
    if any(re.fullmatch(r"[-/]debug:fastlink", word, re.I) for word in record["arguments"]):
        # The PDB of link.exe then only says where the objects are.
        seen = {who: read and {k: v for k, v in read.items() if not k.startswith("debugger's")} for who, read in seen.items()}
    for who, read in seen.items():
        if read is None:
            found.append(("no output", f"{about}: {who}", [str(p) for p in (place / who).iterdir()]))
            return found
    if (problems := facts.broken(place / "bald" / name)) and not facts.broken(place / "link" / name):
        found.append(("broken image", about, problems))
    found += judge(about, seen)
    if capture:
        keep(place, record, capture, work, seen, closed)
    return found


def judge(about, seen):
    """What differs between link.exe's facts and Bald's, and whether LLD agrees with Bald."""
    found, lld = [], seen.get("lld")
    every = float("inf")
    apart = {row["what"]: row["rows"] for row in facts.difference(lld, seen["bald"], every)} if lld else {}
    for row in facts.difference(seen["link"], seen["bald"], every):
        what = row["what"]
        if what in facts.LAYOUT:
            continue
        # Of a list, only the entries that link.exe and Bald do not share: LLD has those that Bald has, and no others.
        listed = all(r[:2] in ("- ", "+ ") for r in row["rows"])
        same = lld is not None and (what not in apart or listed and not {*row["rows"]} & {*apart[what]})
        third = ("LLD refused" if lld is None else "LLD's is as Bald's" if same else
                 "LLD's is as link.exe's" if lld.get(what) == seen["link"].get(what) else "LLD's differs from both")
        found.append((f"{'note: as LLD: ' if same else ''}{what}", about, [f"{row['count']} differ; {third}", *row["rows"][:8]]))
    if (error := seen["bald"].get("debugger's error")) and any(seen["link"].get(f"debugger's {what}") for what in ("functions", "publics")):
        found.append(("debugger's error", about, [error]))
    return found


def read_output(place, who, name):
    """The facts of one linker's output, or None if it is not there."""
    path = place / who / name
    if not path.is_file():
        return None
    seen = facts.image(path)
    pdbs = sorted((place / who).glob("*.pdb"))
    if pdbs:
        seen.update({f"debugger's {k}": v for k, v in (facts.debugger(path, pdbs[0]) or {}).items()})
    seen["has a PDB"] = bool(pdbs)
    # A program without exports can stand beside another image's library.
    libraries = sorted((place / who).glob("*.lib")) if seen["exports"] else []
    seen["import library"] = [f"{p.name.lower()} {row}" for p in libraries for row in facts.import_library(p) or []]
    return seen


def keep(place, record, capture, work, seen, closed):
    """Keep a link's inputs, but only those that this build made or unpacked: Microsoft's libraries stay here.

    So do static libraries of ports in `closed`, whose licence does not let us keep them."""
    files, system, withheld, ltcg = {}, [], {}, []

    def add(path, read):
        if not Path(path).is_relative_to(work):
            system.append(path)
            return
        data = read()
        if LTCG in data:
            ltcg.append(path)
        if others := licences.built_from(data) & closed:
            withheld[path] = sorted(others)
            return
        name = hashlib.sha256(data).hexdigest()
        files[path] = name
        store = capture.parent / "files" / name[:2] / name
        if not store.exists():
            store.parent.mkdir(parents=True, exist_ok=True)
            part = store.with_name(f"{name}-{os.getpid()}")
            part.write_bytes(data)
            try:
                part.replace(store)
            except PermissionError:
                # Another worker is storing the same bytes.
                part.unlink()
    archive = place / "inputs.tar"
    if archive.exists() and not record["lld_status"]:
        with tarfile.open(archive) as tar:
            for member in tar:
                parts = member.name.split("/", 2)
                if member.isfile() and len(parts) == 3 and len(parts[1]) == 1:
                    add(f"{parts[1]}:\\{parts[2].replace('/', '\\')}", lambda m=member: tar.extractfile(m).read())
    for index, path in enumerate(record.get("listed", [])):     # by link.exe, where LLD failed
        add(path, (place / "inputs" / str(index)).read_bytes)
    for index, path in enumerate(record.get("option_files", [])):
        for copy in (place / "options").glob(f"{index}-*"):
            add(path, copy.read_bytes)
    save(capture / f"{place.name}.json", {
        **{k: record[k] for k in ("cwd", "output", "arguments", "LIB", "LINK", "_LINK_")},
        "files": files, "system": sorted(set(system)), "withheld": withheld, "ltcg": bool(ltcg),
        "complete": (archive.exists() and not record["lld_status"] or "listed" in record) and not withheld,
        "link": seen["link"], "lld": seen.get("lld"),
    })
    archive.unlink(missing_ok=True)
    shutil.rmtree(place / "inputs", ignore_errors=True)


OUTPUTS = "out pdb implib map lldmap manifestfile pdbstripped ilk tlbout idlout winmdfile".split()


def replay(options, ports):
    """Link the inputs of an earlier run again with this Bald, and compare with what link.exe made then."""
    work, failed = options.work.resolve(), 0
    bald = work / "tools/bald/lld-link.exe"
    bald.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(options.bald, bald)
    present = {}
    for store in options.previous.glob("**/files"):
        for port in sorted(p for p in store.parent.iterdir() if p.name not in ("files", "copyright") and (not ports or p.name in ports)):
            result = {"port": port.name, "bald": options.commit, "problems": [], "links": 0, "incomplete": 0, "seconds": 0}
            for path in sorted(port.glob("*.json")):
                link = json.loads(path.read_text(encoding="utf-8"))
                gone = [p for p in link["system"] if not Path(p).exists()]
                if not link["complete"] or gone:
                    result["incomplete"] += 1
                    continue
                for file, name in link["files"].items():
                    if present.get(file.lower()) != name:
                        Path(file).parent.mkdir(parents=True, exist_ok=True)
                        shutil.copyfile(store / name[:2] / name, file)
                        present[file.lower()] = name
                place = work / "replay" / path.stem
                side, name = place / "bald", Path(link["output"]).name
                side.mkdir(parents=True)
                Path(link["cwd"]).mkdir(parents=True, exist_ok=True)
                arguments = []
                for word in link["arguments"]:
                    parts = re.fullmatch(r"[/-](\w+):@?(.+)", word)
                    if parts and parts[1].lower() in OUTPUTS:
                        word = f"/{parts[1]}:{side / re.split(r'[/\\\\]', parts[2])[-1]}"
                    arguments.append(word)
                if not any(re.match("[/-]out:", word, re.I) for word in arguments):
                    arguments.append(f"/out:{side / name}")
                response = place / "bald.rsp"
                response.write_text("\n".join(subprocess.list2cmdline([a]) for a in arguments), encoding="utf-8")
                started = time.monotonic()
                code, out = run([bald, f"@{response}"], link["cwd"],
                                env={**environment(), **{k: link[k] for k in ("LIB", "LINK", "_LINK_")}})
                result["seconds"] += time.monotonic()-started
                result["links"] += 1
                seen = {"link": link["link"], "lld": link["lld"], "bald": None if code else read_output(place, "bald", name)}
                if seen["bald"] is None:
                    found = [("refused", name, [f"exit code {code}", *out.splitlines()[:20]])]
                else:
                    found = judge(name, seen)
                    if problems := facts.broken(side / name):
                        found.append(("broken image", name, problems))
                result["problems"] += [{"kind": k, "about": f"{a} ({path.stem})", "rows": r[:20]} for k, a, r in found
                                       if not k.startswith("note")]
                remove(place)
            result["status"] = "problems" if result["problems"] else "ok"
            save(options.results / f"{port.name}-replay.json", result)
            print(f"## {port.name}: {result['status']}, {result['links']} links in {result['seconds']:.1f} s, "
                  f"{result['incomplete']} could not be repeated", flush=True)
            for problem in result["problems"]:
                print("\n      ".join([f"  {problem['kind']}: {problem['about']}", *problem["rows"][:10]]), flush=True)
            failed += result["status"] != "ok"
    return failed


def finished(options, key):
    """Ports that passed in the previous results with the same Bald and tools."""
    if not options.previous:
        return set()
    results = (json.loads(p.read_text(encoding="utf-8")) for p in options.previous.glob("**/*.json") if p.parent.name.startswith("vcpkg-corpus-results"))
    return {r["port"] for r in results if r.get("status") == "ok" and r.get("key") == key}


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--commit", required=True, help="the commit of Bald, to record")
    parser.add_argument("--lld", type=Path, required=True, help="the pinned lld-link.exe")
    parser.add_argument("--work", type=Path, default=Path("D:/w"))
    parser.add_argument("--results", type=Path, required=True)
    parser.add_argument("--capture", type=Path, help="keep the inputs of each link here")
    parser.add_argument("--triplet", choices=TRIPLETS, default="x64-dynamic")
    parser.add_argument("--previous", type=Path, help="earlier results: skip the ports that passed with this Bald")
    parser.add_argument("--suites", action="store_true", help="also run the test suites of suites.toml")
    parser.add_argument("--replay", action="store_true", help="only link the inputs kept in --previous again")
    parser.add_argument("ports", nargs="+", help="ports, or batches of ports.toml")
    options = parser.parse_args()
    if sys.platform == "win32":
        # A program that cannot start must fail, not show a box and wait. The programs started here inherit this.
        ctypes.windll.kernel32.SetErrorMode(0x8003)
    # Git's shell has another link.exe, which makes hard links, before the compiler's directory.
    os.environ["PATH"] = f"{Path(shutil.which('cl')).parent};{os.environ['PATH']}"
    batches = tomllib.loads((HERE / "ports.toml").read_text())
    wanted = [port for name in options.ports for port in batches.get(name, [name])]
    if options.replay:
        failed = replay(options, {re.split(r"[\[:]", port)[0] for port in wanted})
        sys.exit(1 if failed else 0)
    build, failed = Build(options), 0
    done = finished(options, build.key)
    for port in wanted:
        if port in done:
            print(f"## {port}: finished before", flush=True)
            continue
        path = build.results / f"{re.sub(r'\W+', '-', port).strip('-')}.json"
        try:
            result = build.probe(port[6:]) if port.startswith("probe:") else build.port(port)
        except Exception:
            # A fault of this script's: say so, and go on with the other ports.
            result = {"port": port, "status": "script failed", "problems": [], "notes": traceback.format_exc().splitlines()}
        save(path, result)
        report(result)
        failed += result["status"] != "ok"
    print(f"{failed} ports with problems", flush=True)
    sys.exit(1 if failed else 0)


def report(result):
    lines = [f"## {result['port']}: {result['status']}", " ".join(f"{k}={result[k]}" for k in ("link", "bald", "linked", "shadow", "programs", "suite") if k in result)]
    for problem in result["problems"]:
        lines.append(f"  {problem['kind']}: {problem['about']}")
        lines += [f"      {row}" for row in problem["rows"][:10]]
    for note in result["notes"]:
        lines.append(f"  {note}"[:400])
    print("\n".join(lines), flush=True)


if __name__ == "__main__":
    main()
