#!/usr/bin/env python3
"""Make and check the Homebrew link dataset in disposable guests on this Mac. See README.md.

  guests.py capture DIR [--config release] [--config debug] "fmt lz4" "curl zstd"   # each word is one guest
  guests.py pack DIR... --out CHECKED          # packs captures and checks them, on top of the pinned revision
  guests.py replay --bald PATH [FORMULA...]    # links the pinned revision again with Apple's ld and Bald

What a guest made stays in archives that this Mac does not unpack. Only checked packs come out, and their names and hashes are all
that is read of them, and of the published dataset the addresses of the sources."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
from urllib.parse import urlsplit

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
from corpus_store import PACK, sha256
from dataset import CORPUS
from run import MIN_FREE, VM, guard, hosts
import vm as guest_vm

SCRIPTS = "/private/tmp/work/scripts/brew-corpus"
INPUT = "/Volumes/My Shared Files/input"
START = f"set -e; . /opt/corpus/env.sh; mkdir -p /private/tmp/work; cp -R '{INPUT}/scripts' /private/tmp/work/; cd /private/tmp/work"


def guest(name, golden, share, allowed, log, command, out=None, timeout=None, memory=None):
    """Run a command in a fresh guest, and copy the file `out` from it. Returns what is wrong, or None."""
    for folder in ("brew-corpus", "vcpkg-corpus"):
        shutil.copytree(HERE.parent/folder, share/"scripts"/folder, ignore=shutil.ignore_patterns("__pycache__"))
    for path in HERE.parent.glob("corpus_*.py"):
        shutil.copy(path, share/"scripts")
    (share/"allow.txt").write_text((HERE/"allow.txt").read_text()+"".join(f"{host}\n" for host in sorted(allowed)))
    done, status, boot = threading.Event(), {}, None
    threading.Thread(target=guard, args=(name, share, done, status), daemon=True).start()
    try:
        subprocess.run([*VM, "delete", name], capture_output=True)
        subprocess.run([*VM, "clone", golden, name], check=True)
        if memory:
            subprocess.run([*VM, "memory", name, str(memory)], check=True)
        with open(log.with_suffix(".vm.log"), "wb") as file:
            boot = subprocess.Popen([*VM, "run", name, "--share", str(share), "--proxy", "--allow", str(share/"allow.txt"), "--log", str(log.with_suffix(".proxy.jsonl"))],
                                    stdout=file, stderr=file, stdin=subprocess.DEVNULL)
        subprocess.run([*VM, "wait", name], check=True)
        with open(log, "wb") as file:
            code = subprocess.run([*VM, "exec", name, "/bin/bash", "-c", f"{START}; {command}"], stdin=subprocess.DEVNULL, stdout=file, stderr=file, timeout=timeout).returncode
        if code:
            return status.get("stopped") or f"exit {code}"
        if out:
            made = subprocess.run([*VM, "exec", name, "/usr/bin/shasum", "-a", "256", "/private/tmp/work/out.tar"], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE)
            part = out.with_name(f".{out.name}")
            with open(part, "wb") as file:
                code = subprocess.run([*VM, "exec", name, "/bin/cat", "/private/tmp/work/out.tar"], stdin=subprocess.DEVNULL, stdout=file).returncode
            if code or made.returncode or made.stdout[:64].decode(errors="replace") != sha256(part):
                part.unlink()
                return "the archive did not arrive whole"
            part.rename(out)
        return None
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as error:
        return str(error)[:300]
    finally:
        done.set()
        subprocess.run([*VM, "stop", name], capture_output=True)
        if boot:
            try:
                boot.wait(60)
            except subprocess.TimeoutExpired:
                boot.kill()
        subprocess.run([*VM, "delete", name], capture_output=True)
        shutil.rmtree(share, ignore_errors=True)


def described(snapshot):
    """The formulae of a snapshot as `run.hosts` reads them."""
    rows = json.loads(snapshot.read_bytes())
    return {row["name"]: {**row, "test_dependencies": [], "urls": {"stable": row["source"]} if row["source"] else {}} for row in rows}


def with_www(hosts):
    """The hosts, each also with or without its www, to which many send a request on."""
    return hosts | {host.removeprefix("www.") if host.startswith("www.") else f"www.{host}" for host in hosts}


def sources(formulae, names):
    """The hosts of the sources of some formulae and of all that they need."""
    seen, queue, found = set(), list(names), set()
    while queue:
        if (name := queue.pop()) in seen or name not in formulae:
            continue
        seen.add(name)
        found |= hosts(formulae, name)
        queue += formulae[name]["dependencies"]
    return with_www(found)


def free(path, needed=MIN_FREE+(8 << 30)):
    return shutil.disk_usage(path).free > needed


def capture(args):
    args.dir.mkdir(parents=True, exist_ok=True)
    snapshot = args.dir/"formulae.json"
    if not snapshot.exists():
        subprocess.run([sys.executable, HERE/"plan.py", "snapshot", snapshot], check=True)
    formulae = described(snapshot)

    def one(job):
        number, config, names = job
        label = f"{config}-{re.sub('[^a-z0-9]+', '-', names)[:50]}"
        out = args.dir/f"{label}.tar"
        if out.exists():
            return
        if not free(args.dir):
            print(f"{label}: not started, the disk is too full", flush=True)
            return
        share, start = Path(tempfile.mkdtemp(prefix=".share-", dir=args.dir)), time.time()
        shutil.copy(snapshot, share)
        allowed = {host for name in names.split() for host in hosts(formulae, name, args.core)}
        problem = guest(f"dataset-{number}", args.golden, share, allowed, args.dir/f"{label}.log",
                        f"python3 -u {SCRIPTS}/capture.py --config {config} --hours {args.hours} --formulae '{INPUT}/formulae.json' --out capture {names}; "
                        "tar -cf out.tar -C capture units files system.json.gz failures.json logs", out, args.timeout, args.memory)
        print(f"{time.strftime('%H:%M:%S')} {label}: {problem or 'done'}, {(time.time()-start)/60:.0f} min", flush=True)
    jobs = [(number, *job) for number, job in enumerate((config, names) for names in args.formulae for config in args.config or ("release", "debug"))]
    if unknown := {name for names in args.formulae for name in names.split()}-formulae.keys():
        sys.exit(f"unknown formulae: {' '.join(sorted(unknown))}")
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(one, jobs))


def pack(args):
    if args.out.exists():
        sys.exit(f"{args.out} exists")
    args.out.parent.mkdir(parents=True, exist_ok=True)
    share = Path(tempfile.mkdtemp(prefix=".share-", dir=args.out.resolve().parent))
    allowed, unpack = {"data.iana.org", "cas-bridge.xethub.hf.co"}, []
    for folder in args.dirs:
        run = int(folder.resolve().name)
        formulae = described(folder/"formulae.json")
        shutil.copy(folder/"formulae.json", share/f"{run}.json")
        unpack.append(f"mkdir -p corpus/captures/{run}/brew-corpus-formulae; cp '{INPUT}/{run}.json' corpus/captures/{run}/brew-corpus-formulae/formulae.json")
        for number, path in enumerate(sorted(folder.glob("[a-z]*.tar"))):
            subprocess.run(["cp", "-c", path, share/f"{run}-{number}.tar"], check=True)
            place = f"corpus/captures/{run}/brew-corpus-links-{path.stem}"
            unpack.append(f"mkdir -p {place}; tar -xf '{INPUT}/{run}-{number}.tar' -C {place}")
            allowed |= sources(formulae, [name for names in [path.with_suffix(".log").read_text(errors="replace")]
                                          for name in re.findall(r"^(\S+): \d+ links repeated", names, re.M)])
    # The check reads the sources of what is already published, too.
    if CORPUS.pin.exists():
        published = next(CORPUS.source().tables("licenses.jsonl.gz"))
        allowed |= with_www({urlsplit(json.loads(line)["source"]).hostname for line in published.splitlines()})
    dataset = f"python3 -u {SCRIPTS}/dataset.py"
    log = args.out.with_suffix(".log")
    out = args.out.with_suffix(".tar")
    problem = guest("dataset-pack", args.golden, share, allowed, log,
                    f"brew install ripgrep >/dev/null 2>&1; export HOMEBREW_CORPUS=$PWD/corpus; {'; '.join(unpack)}; {dataset} publish checked; "
                    # The check needs only the packs and the lists of Apple's files, and the disk is small.
                    f"rm -rf corpus/cas corpus/captures/*/*/files; {dataset} check checked; "
                    "tar -cf out.tar -C checked .", out)
    print("".join(log.read_text(errors="replace").splitlines(keepends=True)[-40:]))
    if problem:
        sys.exit(f"nothing was packed: {problem}")
    names = re.compile(rf"{PACK}|SHA256SUMS|[A-Z]+\.md|[a-z-]+\.(csv|jsonl)\.gz")
    with tarfile.open(out) as tar:
        for member in tar:
            name = member.name.removeprefix("./")
            if member.isfile() and names.fullmatch(name):
                (args.out/name).parent.mkdir(parents=True, exist_ok=True)
                with tar.extractfile(member) as source, open(args.out/name, "wb") as target:
                    shutil.copyfileobj(source, target)
            elif not member.isdir():
                sys.exit(f"{name} does not belong to the dataset")
    out.unlink()
    print(f"checked: {args.out}. Publish it with dataset.py upload {args.out}")


def replay(args):
    work = guest_vm.ROOT/"replay"
    work.mkdir(parents=True, exist_ok=True)
    share = Path(tempfile.mkdtemp(prefix=".share-", dir=work))
    subprocess.run(["cp", "-c", args.bald, share/"ld64.lld"], check=True)
    log = work/f"{time.strftime('%Y%m%d-%H%M%S')}.log"
    problem = guest("dataset-replay", args.golden, share, {"cas-bridge.xethub.hf.co"}, log,
                    f"export HOMEBREW_CORPUS=$PWD/corpus; [ -e {'/Library/Developer/CommandLineTools/usr/bin/ld-apple'} ]; "
                    f"python3 -u {SCRIPTS}/replay.py --apple --linker 'bald={INPUT}/ld64.lld' {' '.join(args.formulae)}")
    print(log.read_text(errors="replace")[-6000:])
    print(f"log: {log}")
    if problem:
        sys.exit(problem)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--golden", default="golden-264")
    commands = parser.add_subparsers(dest="command", required=True)
    one = commands.add_parser("capture")
    one.add_argument("dir", type=Path, help="its name is a number, such as 2026122901: captures with a higher one are newer")
    one.add_argument("formulae", nargs="+")
    one.add_argument("--config", action="append", choices=("release", "debug"))
    one.add_argument("--core", type=Path, help="a checkout of homebrew-core, read as text for the hosts of patches")
    one.add_argument("--jobs", type=int, choices=(1, 2), default=2, help="guests at once; macOS allows two")
    one.add_argument("--timeout", type=int, default=5*3600, help="seconds for a guest")
    one.add_argument("--hours", type=int, default=1, help="for the build of one formula")
    one.add_argument("--memory", type=int, metavar="GB", help="for each guest (default: what the image has)")
    one = commands.add_parser("pack")
    one.add_argument("dirs", nargs="+", type=Path)
    one.add_argument("--out", type=Path, required=True)
    one = commands.add_parser("replay")
    one.add_argument("--bald", type=Path, required=True)
    one.add_argument("formulae", nargs="*")
    args = parser.parse_args()
    if args.command == "capture" and not re.fullmatch(r"\d+", args.dir.name):
        parser.error("the directory's name must be a number")
    dict(capture=capture, pack=pack, replay=replay)[args.command](args)


if __name__ == "__main__":
    main()
