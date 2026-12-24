#!/usr/bin/env -S python3 -I
"""Build Homebrew formulae in disposable guests and collect their links.

  run.py --golden NAME --bald PATH --results DIR [--mode capture|bald] FORMULA...

Each formula gets a fresh clone of the golden guest, which is deleted
afterwards. The guest may download only from the hosts in allow.txt and those
named by the formula and its dependencies in formula.json (see proxy.py).

Results are untrusted data. The host stores the guest's archive without
unpacking it, and reads only the JSON files, whose sizes are capped.
Finished formulae are skipped, so a run can be resumed.
"""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile, threading, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import urlsplit

HERE = Path(__file__).resolve().parent
VM = [sys.executable, "-I", str(HERE / "vm.py")]
MAX_ARCHIVE = 12 << 30
MAX_JSON = 256 << 20
MIN_FREE = 12 << 30


def hosts(formulae, name, core=None):
    """Download hosts of a formula and of everything it needs."""
    seen, queue, found = set(), [name], set()
    while queue:
        current = queue.pop()
        if current in seen or current not in formulae:
            continue
        seen.add(current)
        f = formulae[current]
        queue += f["dependencies"] + f["build_dependencies"] + f["test_dependencies"]
        if current == name:
            for url in f["urls"].values():
                if host := urlsplit(url["url"]).hostname:
                    found.add(host)
            # The API leaves out resources and patches.
            source = core / f["ruby_source_path"] if core else None
            if source and source.is_file() and not source.is_symlink():
                found.update(re.findall(r'\burl\s+"https?://([A-Za-z0-9.-]+)/', source.read_text(errors="replace")))
    return found


def guest_stream(vm, command, target, limit):
    """Copy a guest command's output to a file, up to `limit` bytes."""
    p = subprocess.Popen([*VM, "exec", vm, "/bin/bash", "-c", command], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE)
    size = 0
    with open(target, "wb") as out:
        while chunk := p.stdout.read(1 << 20):
            size += len(chunk)
            if size > limit:
                p.kill()
                p.wait()
                return "too large"
            out.write(chunk)
    return p.wait()


def guest_archive(vm, names, target):
    """Fetch guest directories as one archive and check that it arrived whole."""
    # Written to a file first: tar pads compressed output on a pipe, which some readers reject.
    made = subprocess.run([*VM, "exec", vm, "/bin/bash", "-c",
                           f"cd /private/tmp/corpus && tar -cf /private/tmp/send.tar.gz -z {names} && "
                           "shasum -a 256 /private/tmp/send.tar.gz"], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE)
    code = guest_stream(vm, "cat /private/tmp/send.tar.gz", target, MAX_ARCHIVE)
    if made.returncode or code:
        return f"tar {made.returncode}, copy {code}"
    digest = hashlib.sha256()
    with open(target, "rb") as f:
        while chunk := f.read(1 << 20):
            digest.update(chunk)
    return 0 if made.stdout[:64].decode(errors="replace") == digest.hexdigest() else "hash mismatch"


def guard(vm, path, done, status):
    """Stop a guest whose disk would fill the host's."""
    while not done.wait(5):
        if shutil.disk_usage(path).free < MIN_FREE:
            status["stopped"] = "host disk low"
            subprocess.run([*VM, "stop", vm], capture_output=True)
            return


def one(args, formulae, formula):
    dest = args.results / args.mode / formula
    if (dest / "done.json").exists():
        return "already done"
    shutil.rmtree(dest, ignore_errors=True)
    dest.mkdir(parents=True)
    vm = "job-" + "".join(c if c.isalnum() else "-" for c in formula)
    share = Path(tempfile.mkdtemp(prefix="share-", dir=args.results))
    shutil.copytree(HERE / "guest", share / "guest")
    subprocess.run(["cp", "-c", str(args.bald), str(share / "bald")], check=True)
    allow = dest / "allow.txt"
    allow.write_text((HERE / "allow.txt").read_text() + "\n".join(sorted(hosts(formulae, formula, args.core) | set(args.host))) + "\n")
    start, status = time.time(), {}
    boot = None
    done = threading.Event()
    threading.Thread(target=guard, args=(vm, args.results, done, status), daemon=True).start()
    # The Command Line Tools stay selected unless the formula asks for Xcode.
    xcode = "" if all(r["name"] != "xcode" for r in formulae[formula]["requirements"]) else "clt" if args.clt else "xcode"
    try:
        subprocess.run([*VM, "delete", vm], capture_output=True)
        subprocess.run([*VM, "clone", args.golden, vm], check=True)
        with open(dest / "vm.log", "wb") as log:
            boot = subprocess.Popen([*VM, "run", vm, "--share", str(share), "--proxy", "--allow", str(allow),
                                     "--log", str(dest / "proxy.jsonl")], stdout=log, stderr=log, stdin=subprocess.DEVNULL)
        subprocess.run([*VM, "wait", vm], check=True)
        status["boot_seconds"] = round(time.time() - start, 1)
        install = "cp '/Volumes/My Shared Files/input/guest/'* /opt/corpus/ && /opt/corpus/build.sh "
        try:
            status["build_exit"] = subprocess.run(
                [*VM, "exec", vm, "/bin/bash", "-c", f"{install} '{formula}' {args.mode} {xcode}"],
                stdin=subprocess.DEVNULL, capture_output=True, timeout=args.timeout).returncode
        except subprocess.TimeoutExpired:
            status["build_exit"] = "timeout"
        work = "cd /private/tmp/corpus"
        status["steps"] = guest_stream(vm, f"{work} && cat steps.jsonl", dest / "steps.jsonl", MAX_JSON)
        status["records"] = guest_stream(vm, f"{work} && for f in records/*.json; do cat $f; echo; done", dest / "records.jsonl", MAX_JSON)
        status["checks"] = guest_stream(vm, f"{work} && cat checks.json 2>/dev/null || echo '[]'", dest / "checks.json", MAX_JSON)
        status["logs"] = guest_archive(vm, "logs", dest / "logs.tar.gz")
        if args.mode == "capture" and (dest / "records.jsonl").stat().st_size > 1:
            status["archive"] = guest_archive(vm, "records store out", dest / "links.tar.gz")
        status["guest_disk"] = subprocess.run([*VM, "exec", vm, "/bin/df", "-h", "/System/Volumes/Data"], stdin=subprocess.DEVNULL,
                                              capture_output=True, text=True, errors="replace").stdout[-200:]
    except subprocess.CalledProcessError as e:
        status["error"] = str(e)
    finally:
        done.set()
        subprocess.run([*VM, "stop", vm], capture_output=True)
        if boot:
            try:
                boot.wait(60)
            except subprocess.TimeoutExpired:
                boot.kill()
        if not args.keep:
            subprocess.run([*VM, "delete", vm], capture_output=True)
        shutil.rmtree(share, ignore_errors=True)
    status["seconds"] = round(time.time() - start, 1)
    if "error" not in status and "stopped" not in status:
        (dest / "done.json").write_text(json.dumps(status))
    return json.dumps(status)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--golden", default="golden"); parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--results", type=Path, required=True); parser.add_argument("--formulae", type=Path, required=True, help="formula.json from formulae.brew.sh")
    parser.add_argument("--mode", choices=("capture", "bald"), default="capture")
    parser.add_argument("--timeout", type=int, default=5400); parser.add_argument("--host", action="append", default=[], help="extra allowed host")
    parser.add_argument("--core", type=Path, help="homebrew-core checkout, read as text for resource hosts")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1, help="guests at once; macOS allows two")
    parser.add_argument("--clt", action="store_true", help="use the Command Line Tools also for formulae that ask for Xcode, for their newer Swift")
    parser.add_argument("--keep", action="store_true", help="leave the guest for inspection"); parser.add_argument("formula", nargs="+")
    args = parser.parse_args()
    args.results = args.results.resolve()
    args.results.mkdir(parents=True, exist_ok=True)
    formulae = {f["name"]: f for f in json.loads(args.formulae.read_text())}
    unknown = [f for f in args.formula if f not in formulae]
    if unknown:
        parser.error(f"not in formula.json: {' '.join(unknown)}")
    full = threading.Event()

    def job(formula):
        if full.is_set() or shutil.disk_usage(args.results).free < 20 << 30:
            full.set()
            return
        print(f"{time.strftime('%H:%M:%S')} {formula}: {one(args, formulae, formula)}", flush=True)

    with ThreadPoolExecutor(args.jobs) as pool:
        for result in [pool.submit(job, formula) for formula in dict.fromkeys(args.formula)]:
            result.result()
    if full.is_set():
        print("less than 20 GB free; stopped", file=sys.stderr)
        sys.exit(75)


if __name__ == "__main__":
    main()
