#!/usr/bin/env -S python3 -I
"""Time captured links in one fresh guest with no network.

  bench.py --golden IMAGE --out FILE.jsonl --bald NAME=PATH... [--mold PATH] FORMULA=links.tar.gz...

Each link runs under Apple's ld and every named bald, the first one changing
each round. Only size-limited JSON comes back; the inputs and the outputs,
which are untrusted, stay in the guest.
"""
import argparse, json, shutil, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
VM = [sys.executable, "-I", str(HERE / "vm.py")]
INPUT = "/Volumes/My Shared Files/input"

parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
parser.add_argument("--golden", required=True); parser.add_argument("--out", type=Path, required=True)
parser.add_argument("--bald", action="append", required=True, help="NAME=PATH")
parser.add_argument("--mold", type=Path, help="the mold executable"); parser.add_argument("--match", default="", help="regular expression an output's path must match")
parser.add_argument("--rounds", type=int, default=6); parser.add_argument("--min-seconds", type=float, default=5)
parser.add_argument("--most", type=int, default=8, help="links per formula, slowest first"); parser.add_argument("archive", nargs="+")
args = parser.parse_args()
linkers = dict(b.split("=", 1) for b in args.bald)
archives = dict(a.split("=", 1) for a in args.archive)
share = Path(tempfile.mkdtemp(prefix="bench-", dir=args.out.resolve().parent))
name, boot = "bench", None
try:
    for link, path in linkers.items():
        (share / link).mkdir()
        subprocess.run(["cp", "-c", path, str(share / link / "ld64.lld")], check=True)
    if args.mold:
        (share / "mold").mkdir()
        subprocess.run(["cp", "-c", str(args.mold), str(share / "mold/ld64.mold")], check=True)
    for index, path in enumerate(archives.values()):
        subprocess.run(["cp", "-c", path, str(share / f"{index}.tar.gz")], check=True)
    shutil.copy(HERE / "guest/bench.py", share / "bench.py")
    (share / "spec.json").write_text(json.dumps({
        "rounds": args.rounds, "min_seconds": args.min_seconds, "most": args.most, "match": args.match,
        "linkers": {"apple": "APPLE", **{n: f"/opt/corpus/bench/{n}/ld64.lld" for n in linkers},
                    **({"mold": "/opt/corpus/bench/mold/ld64.mold"} if args.mold else {})},
        "archives": {f: f"{INPUT}/{i}.tar.gz" for i, f in enumerate(archives)}}))
    subprocess.run([*VM, "delete", name], capture_output=True)
    subprocess.run([*VM, "clone", args.golden, name], check=True)
    boot = subprocess.Popen([*VM, "run", name, "--share", str(share)], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    subprocess.run([*VM, "wait", name], check=True)
    setup = (f"mkdir -p /opt/corpus/bench && cd '{INPUT}' && cp -R {' '.join([*linkers, *(['mold'] if args.mold else [])])} /opt/corpus/bench/ && "
             "APPLE=$(dirname \"$(xcrun -f ld)\")/ld-apple && test -x \"$APPLE\" && "
             "sed \"s#\\\"APPLE\\\"#\\\"$APPLE\\\"#\" spec.json > /private/tmp/spec.json && "
             "exec /usr/bin/python3 -I bench.py /private/tmp/spec.json")
    p = subprocess.Popen([*VM, "exec", name, "/bin/bash", "-c", setup], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE)
    size = 0
    with open(args.out, "wb") as out:
        while chunk := p.stdout.read1(1 << 16):
            size += len(chunk)
            if size > 32 << 20:
                p.kill(); break
            out.write(chunk); out.flush()
    print("exit", p.wait())
finally:
    subprocess.run([*VM, "stop", name], capture_output=True)
    if boot:
        try:
            boot.wait(60)
        except subprocess.TimeoutExpired:
            boot.kill()
    subprocess.run([*VM, "delete", name], capture_output=True)
    shutil.rmtree(share, ignore_errors=True)
