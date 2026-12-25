"""Time captured links in a guest: bench.py SPEC.json, printing one JSON line per link.

SPEC: {"rounds": N, "min_seconds": S, "linkers": {NAME: PATH}, "archives": {FORMULA: PATH}, "pause": S}
A round runs every linker once and the next starts with another, so no
linker always finds what the previous one warmed.
"""
import json, os, re, shutil, subprocess, sys, tempfile, time

SKIP, MOVE = ("-dependency_info", "-cache_path_lto", "-order_file_statistics", "-trace_file"), ("-map", "-object_path_lto", "-o")


def command(args, folder):
    out, i = [], 0
    while i < len(args):
        if args[i] in SKIP + MOVE and i + 1 < len(args):
            if args[i] in MOVE:
                out += [args[i], f"{folder}/{'out' if args[i] == '-o' else args[i][1:]}"]
            i += 1
        else:
            out.append(args[i])
        i += 1
    return out


def once(linker, record, folder, env):
    """One link. Bald and Mold fork unless told not to, which would hide their CPU time."""
    extra = [] if linker.endswith("/ld-apple") else ["--no-fork"]
    shutil.rmtree(folder, ignore_errors=True)
    os.makedirs(folder)
    with open(f"{folder}/err", "wb") as err:
        start = time.monotonic()
        p = subprocess.Popen([linker, *extra, *command(record["args"], folder)], cwd=record["cwd"], env=env, stdout=subprocess.DEVNULL, stderr=err)
        _, status, usage = os.wait4(p.pid, 0)
        return time.monotonic() - start, usage.ru_utime + usage.ru_stime, usage.ru_maxrss, status


def facts(path):
    names = subprocess.run(["/usr/bin/nm", "-U", path], capture_output=True, text=True, errors="replace").stdout.splitlines()
    kinds = [line.split()[1] for line in names if len(line.split()) > 2]
    exports = subprocess.run(["/usr/bin/dyld_info", "-exports", path], capture_output=True, text=True, errors="replace").stdout
    return {"size": os.path.getsize(path), "text_symbols": sum(k in "tT" for k in kinds), "symbols": len(kinds),
            "exports": len(re.findall(r"^\s+0x", exports, re.M))}


def main():
    with open(sys.argv[1]) as f:
        spec = json.load(f)
    for formula, archive in spec["archives"].items():
        work = tempfile.mkdtemp(prefix="bench-", dir="/private/tmp")
        subprocess.run(["/usr/bin/tar", "-xzf", archive, "-C", work], check=True)
        records = []
        for name in os.listdir(f"{work}/records"):
            with open(f"{work}/records/{name}") as f:
                record = json.load(f)
            if record.get("apple_exit") == 0 and record["apple_seconds"] >= spec["min_seconds"] and not record["probe"] and re.search(spec.get("match", ""), record["output"]):
                records.append(record)
        for record in sorted(records, key=lambda r: -r["apple_seconds"])[:spec.get("most", 8)]:
            result = {"formula": formula, "output": record["output"], "captured": [record["apple_seconds"], record.get("bald_seconds")]}
            try:
                os.makedirs(record["cwd"], exist_ok=True)
                for item in record["inputs"]:
                    path = os.path.join(record["cwd"], item["path"])
                    if item.get("missing") or item.get("system"):
                        continue
                    os.makedirs(os.path.dirname(path), exist_ok=True)
                    if os.path.lexists(path):
                        os.remove(path)
                    shutil.copyfile(f"{work}/store/{item['sha256']}", path)
                # A record names an archive by what its symlink led to, and leaves out one the link took nothing from.
                named = {os.path.basename(i["path"]): i["sha256"] for i in record["inputs"] if i.get("sha256") and not i.get("system")}
                for name in record["args"]:
                    path = os.path.join(record["cwd"], name)
                    if name.endswith(".a") and not name.startswith("-") and not os.path.exists(path):
                        os.makedirs(os.path.dirname(path), exist_ok=True)
                        if os.path.basename(name) in named:
                            shutil.copyfile(f"{work}/store/{named[os.path.basename(name)]}", path)
                            continue
                        with open(path, "wb") as f:
                            f.write(b"!<arch>\n")
                env = dict(record["env"], PATH="/usr/bin:/bin", HOME=os.environ.get("HOME", "/"), BALD_CACHE="0", TMPDIR="/private/tmp")
                names, runs = list(spec["linkers"]), {n: [] for n in spec["linkers"]}
                for name in names:  # warm the files, and see that each works
                    folder = f"{work}/{name}"
                    _, _, _, status = once(spec["linkers"][name], record, folder, env)
                    if status or not os.path.exists(f"{folder}/out"):
                        with open(f"{folder}/err", errors="replace") as f:
                            result.setdefault("failed", {})[name] = f.read()[:2000]
                    else:
                        result.setdefault("facts", {})[name] = facts(f"{folder}/out")
                works = [n for n in names if n not in result.get("failed", {})]
                for index in range(spec["rounds"]):
                    for name in works[index % len(works):] + works[:index % len(works)]:
                        wall, cpu, rss, _ = once(spec["linkers"][name], record, f"{work}/{name}", env)
                        runs[name].append([round(wall, 4), round(cpu, 3), rss])
                        time.sleep(spec.get("pause", 1))
                result["runs"] = runs
            except Exception as e:
                result["error"] = repr(e)
            print(json.dumps(result), flush=True)
        shutil.rmtree(work, ignore_errors=True)


main()
