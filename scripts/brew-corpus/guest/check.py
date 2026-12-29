"""Compare Apple ld's and bald's outputs of every captured link; write checks.json."""
import json, os, re, subprocess
from collections import Counter

WORK = "/private/tmp/corpus"


def run(*command):
    p = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return p.returncode, p.stdout.decode(errors="replace")


def describe(path):
    code, header = run("otool", "-hv", path)
    info = {}
    kind = re.search(r"\b(EXECUTE|DYLIB|BUNDLE|OBJECT|DYLINKER|KEXTBUNDLE)\b(.*)", header)
    info["filetype"] = kind.group(1) if kind else None
    if kind:
        info["flags"] = sorted(w for w in kind.group(2).split() if not w.isdigit())
    _, commands = run("otool", "-l", path)
    info["commands"] = dict(Counter(re.findall(r"^\s+cmd (\S+)", commands, re.M)))
    info["platform"] = re.findall(r"^\s+(platform|minos|sdk) (\S+)", commands, re.M)
    info["dylibs"] = re.findall(r"cmd (LC_\w*DYLIB)\s+cmdsize \d+\s+name (.+?) \(offset", commands)
    info["dylibs"] = [d for d in info["dylibs"] if d[0] != "LC_ID_DYLIB"]
    info["rpaths"] = re.findall(r"^\s+path (.+?) \(offset", commands, re.M)
    info["protections"] = re.findall(r"segname (\S+)\n\s+vmaddr \S+\n\s+vmsize \S+\n\s+fileoff \d+\n\s+filesize \d+\n\s+maxprot (\S+)\n\s+initprot (\S+)", commands)
    info["sections"] = sorted(set(re.findall(r"sectname (\S+)\n\s+segname (\S+)", commands)))
    if info["filetype"] == "OBJECT":
        _, names = run("nm", "-gj", path)
        info["exports"] = sorted(set(names.split()))
        return info
    _, exports = run("dyld_info", "-exports", path)
    info["exports"] = sorted(re.sub(r"^\s*0x[0-9A-Fa-f]+\s+", "", l).strip() for l in exports.splitlines()
                             if re.match(r"\s*(0x|\[)", l))
    _, imports = run("dyld_info", "-imports", path)
    info["imports"] = sorted(set(re.sub(r"^\s*0x[0-9A-Fa-f]+\s+", "", l).strip() for l in imports.splitlines()
                                 if "(from" in l))
    code, text = run("codesign", "--verify", "--strict", path)
    info["signature"] = "ok" if code == 0 else text.replace(path, "FILE").strip()[-300:]
    return info


def main():
    rows = []
    for name in sorted(os.listdir(f"{WORK}/out")) if os.path.isdir(f"{WORK}/out") else []:
        pair = [f"{WORK}/out/{name}/{side}" for side in ("apple", "bald")]
        if not all(map(os.path.isfile, pair)):
            continue
        apple, bald = map(describe, pair)
        row = {"id": name, "filetype": apple["filetype"], "sizes": [os.path.getsize(p) for p in pair], "differences": {}}
        for key in apple.keys() | bald.keys():
            a, b = apple.get(key), bald.get(key)
            if a == b:
                continue
            if isinstance(a, list) and isinstance(b, list):
                only = lambda x, y: [e for e in x if e not in set(map(repr, y)) and repr(e) not in set(map(repr, y))][:40]
                a, b = only(a, b) or "order or count", only(b, a) or "order or count"
            row["differences"][key] = {"apple": a, "bald": b}
        rows.append(row)
    with open(f"{WORK}/checks.json", "w") as f:
        json.dump(rows, f)


if __name__ == "__main__":
    main()
