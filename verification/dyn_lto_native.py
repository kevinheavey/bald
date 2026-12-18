"""Compare complete resolution vectors."""
import argparse
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from lean_replay import lean_command
from link_probe import HERE, artifacts

ROOT = HERE.parent


def rust(tmp):
    out = subprocess.run(["cargo", "build", "--locked", "--lib", "-p", "bald-lto-resolution",
                          "--message-format=json-render-diagnostics"], cwd=ROOT, check=True,
                         text=True, stdout=subprocess.PIPE)
    events = [e for e in map(json.loads, out.stdout.splitlines()) if e["reason"] == "compiler-artifact"]
    libs, deps = artifacts({"bald_lto_resolution", "bald_lto_abi", "bald_lto_comdat", "bald_input_types"},
                           events=events)
    args = ["rustc", "--edition=2024", "-Cstrip=debuginfo", *(f"-Ldependency={d}" for d in sorted(deps))]
    for name, path in libs.items():
        args.extend(["--extern", f"{name}={path}"])
    subprocess.run([*args, HERE / "dyn_lto_probe.rs", "-o", tmp / "probe"], check=True)
    with (tmp / "rust").open("w") as output:
        subprocess.run([tmp / "probe"], stdout=output, check=True)


def links(tmp, linker):
    # GCC sends its local lto-wrapper a response file. Preserve the exact
    # resolution rows before GCC deletes the temporary copy in LLD mode.
    wrapper = subprocess.check_output(["gcc", "-print-prog-name=lto-wrapper"], text=True).strip()
    scripts = {
        "ld": '#!/bin/sh\nexec "$ELF_LINKER" --flavor "$MODE" "$@"\n',
        "lto-wrapper": r'''#!/bin/sh
set -eu
check() {
    case "$1" in -fresolution=*) cp "${1#-fresolution=}" "$ANSWERS";; esac
}
for opt do
    case "$opt" in
        @*) while read -r w; do check "$w"; done < "${opt#@}" ;;
        *) check "$opt" ;;
    esac
done
exec "$REAL_LTO" "$@"
'''}
    for key, script in scripts.items():
        (tmp / key).write_text(script)
        (tmp / key).chmod(0o755)
    sources = {
        "entry": "extern int choose(void); int run(void){return choose();}",
        "unused": "int never(void){return 40;}",
        "member": "extern int bridge(void); int choose(void){return 2+bridge();} int other(void){return 17;}",
        "bridge": "extern int helper(void); int bridge(void){return 3+helper();}",
        "helper": "int helper(void){return 5;}"}
    labels = {}
    for key, src in sources.items():
        flags = [] if key in ("entry", "helper") else ["-flto", "-fno-fat-lto-objects"]
        subprocess.run(["gcc", "-c", "-x", "c", "-fPIC", *flags, "-o", key+".o", "-"],
                       cwd=tmp, check=True, text=True, input=src)
        if flags:
            sections = subprocess.check_output(["readelf", "-SW", key+".o"], cwd=tmp, text=True)
            uid = int(re.search(r"\.gnu\.lto_\.symtab\.([0-9a-f]+) ", sections)[1], 16)
            assert uid not in labels
            labels[uid] = key+".o"
    (tmp / "script").write_text("{ global: run; local: *; };\n")
    subprocess.run(["gcc", "-shared", "-nostdlib", "-o", "helper.so", "helper.o", "-Wl,-soname,helper.so"],
                   cwd=tmp, check=True)
    codes = dict(line.split() for line in
                 subprocess.check_output([tmp / "probe", "--codes"], text=True).splitlines())
    cases = []
    for shared, reverse in itertools.product([0, 1], repeat=2):
        files = ["unused.o", "bridge.o", "member.o"]
        if not shared:
            files.insert(1, "helper.o")
        if reverse:
            files.reverse()
        lib = f"lib{shared}{reverse}.a"
        subprocess.run(["gcc-ar", "crs", lib, *files], cwd=tmp, check=True)
        for mode, style in itertools.product(["ld.lld", "ld.bfd"], ["export", "exclude", "local"]):
            name = f"main{len(cases)}.so"
            args = ["gcc", "-B"+str(tmp)+"/", "-shared", "-nostdlib", "-flto", "-o", name, "entry.o", lib,
                    f"-Wl,--why-extract={name}.why,-soname,{name},--hash-style=both"]
            if shared:
                args.extend(["-Wl,--as-needed", "helper.so"])
            if style == "exclude":
                args.append("-Wl,--exclude-libs=" + lib)
            if style == "local":
                args.append("-Wl,--version-script=script")
            answers = tmp / (name + ".res")
            env = dict(os.environ, REAL_LTO=wrapper, ELF_LINKER=str(linker), MODE=mode, ANSWERS=str(answers))
            subprocess.run(args, cwd=tmp, check=True, env=env)
            data = iter(answers.read_text().splitlines())
            rows = []
            for _ in range(int(next(data))):
                _, count = next(data).rsplit(" ", 1)
                for _ in range(int(count)):
                    slot, uid, code, symbol = next(data).split()
                    label = labels[int(uid, 16)]
                    rows.append(f"{label} {slot} {symbol} {codes[code]}")
            assert next(data, None) is None
            (tmp / (name+".rows")).write_text("\n".join(rows)+"\n")
            subprocess.run(["python3", "-c",
                            "import ctypes,sys; assert ctypes.CDLL(sys.argv[1]).run() == 10", str(tmp / name)],
                           check=True, env=dict(env, LD_LIBRARY_PATH=str(tmp)))
            cases.append(f"{name} {lib} {mode} {style} {shared}")
    (tmp / "links").write_text("\n".join(cases)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        rust(Path(folder))
        links(Path(folder), args.linker.resolve())
        subprocess.run([*lean_command("DynLtoReplay"), folder], check=True)
