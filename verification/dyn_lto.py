"""Check the LTO plugin answer graph and compare complete resolution vectors."""
import argparse
from hashlib import sha256
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from link_probe import HERE, artifacts

ROOT = HERE.parent
PIN = "5c1cf3e683ab638d8974863151d903375fcc86b9e9cc40a6de65e24408363970"


def project(body):
    """Trace every switch of resolve_one on its normal edges.

    Inputs name the already evaluated field accesses and lookup results.
    The query is split at joins that assign temporary booleans and at the
    winner dispatch. All LDPR stores come from MIR.
    """
    blocks = {int(n): b.strip() for n, b in re.findall(
        r"^    bb(\d+): \{\n(.*?)^    \}", body, re.S | re.M)}
    abi = (ROOT / "crates/bald-lto-abi/src/lib.rs").read_text()
    constants = dict(re.findall(r"pub const (LDPR_\w+): c_int = (\d+);", abi))
    seen = set()
    out = ["-- Generated from bald-lto-resolution by dyn_lto.py.", "import Std", "",
           "namespace Relr.Dynamic.Lto.Mir", ""]
    for name, value in sorted(constants.items()):
        out.append(f"def {name} : Nat := {value}")
    out.append("")

    def emit(name, args, start, inputs, stops, scalar="Nat", extra=""):
        def walk(n):
            if n in stops:
                return stops[n]
            seen.add(n)
            if n == 69 and name == "exportable":
                return walk(72)
            b = blocks[n]
            if m := re.search(r"_0 = const bald_lto_abi::(LDPR_\w+);", b):
                assert b.endswith("goto -> bb129;") and blocks[129] == "return;"
                seen.add(129)
                return m[1]
            if m := re.search(r"switchInt\((.*)\) -> \[(.*)\];", b):
                var = m[1]
                key = int(re.fullmatch(r"(?:move|copy) _(\d+)", var)[1]) if var != "copy ((*_1).1: u8)" else 0
                label = inputs[key]
                pairs = re.findall(r"(\d+|otherwise): bb(\d+)", m[2])
                assert pairs[-1][0] == "otherwise"
                if label.startswith("#"):
                    # Multiway dispatch on a byte or an enum discriminant.
                    result = walk(int(pairs[-1][1]))
                    for value, dest in reversed(pairs[:-1]):
                        result = f"(if {label[1:]} == {value} then {walk(int(dest))} else {result})"
                    return result
                assert len(pairs) == 2 and pairs[0][0] == "0"
                return f"(if {label} then {walk(int(pairs[1][1]))} else {walk(int(pairs[0][1]))})"
            if m := re.search(r"(?:return: |success: |goto -> )bb(\d+)", b):
                return walk(int(m[1]))
            raise ValueError((n, b))
        params = f"({args} : Bool) " if args else ""
        expr = walk(start)
        out.extend([f"def {name} {extra}{params}: {scalar} :=", "  " + expr, ""])

    # Check actual true and false stores at discriminant joins.
    def bit(t, f, var, end):
        for n, value in [(t, "true"), (f, "false")]:
            assert blocks[n] == f"_{var} = const {value};\n        goto -> bb{end};"
            seen.add(n)
        return {t: "true", f: "false"}

    emit("defined", "", 0, {0: "#k"}, bit(2, 1, 11, 3), "Bool", "(k : Nat) ")
    emit("lost", "defn comdat", 3, {11: "defn", 12: "comdat"}, {7: "0"})
    emit("exclude", "lld common owner fallback", 7, {20: "lld", 21: "common"},
         {13: "owner", 14: "fallback"}, "Bool")
    assert "_19 = Option::<bool>::unwrap_or" in blocks[13] and "_19 = copy _10;" in blocks[14]
    seen.update([13, 14])
    emit("reference", "", 21, {0: "#k"}, bit(23, 22, 38, 24), "Bool", "(k : Nat) ")
    emit("script", "lld", 15, {37: "lld", 38: "ref", 39: "changed", 41: "absolute"},
         {21: "refGate", 30: "0"}, extra="(refGate : Nat) ")
    emit("overrideRef", "ref changed absolute", 24, {38: "ref", 39: "changed", 41: "absolute"}, {30: "0"})
    emit("route", "", 30, {0: "#k"}, {32: "defn", 33: "ref"}, extra="(k defn ref : Nat) ")
    assert blocks[34] == "unreachable;"
    seen.add(34)
    for n, start, present, alt, targets in [
            ("routeRef", 33, 44, 43, {37: "absent", 36: "ir"}),
            ("routeDef", 32, 62, 61, {57: "absent", 58: "ir", 60: "native"})]:
        emit(n, "", start, {present: "#present", alt: "#tag"}, {34: "0", **targets},
             extra="(present tag absent ir native : Nat) " if start == 32 else "(present tag absent ir : Nat) ")
    emit("noRef", "changed native dynamic", 37, {45: "changed", 57: "native", 59: "dynamic"}, {})
    emit("irRef", "foreign", 36, {49: "foreign"}, {})
    emit("nativeDef", "gcc", 60, {32: "gcc"}, {})
    emit("irDef", "same", 58, {67: "same"}, {64: "won", 65: "lostIR"}, extra="(won lostIR : Nat) ")
    emit("hidden", "", 69, {77: "#vis"}, bit(71, 70, 76, 72), "Bool", "(vis : Nat) ")
    emit("exportable", "excluded hidden scripted", 64, {75: "excluded", 76: "hidden"},
         {73: "scripted", 74: "false"}, "Bool")
    assert "_74 = const false;" in blocks[74] and "_74 = Option" in blocks[73]
    seen.update([73, 74])
    emit("prevail", "lld preserve nativeRef visible sharedLater native dynamic listed", 75,
         {83: "preserve", 84: "lld", 85: "nativeRef", 87: "lld", 88: "visible", 89: "sharedLater",
          94: "native", 96: "lld", 97: "visible", 98: "dynamic", 100: "listed"}, {93: "rest"},
         extra="(rest : Nat) ")
    emit("exports", "lld preserve visible rawDynamic exportAll listed", 93,
         {103: "lld", 104: "preserve", 105: "visible", 106: "rawDynamic", 108: "exportAll",
          109: "lld", 110: "listed"}, {})
    emit("otherIR", "foreign lld common different versioned", 65,
         {115: "foreign", 127: "lld", 128: "common", 130: "different", 141: "versioned"}, {})
    emit("noDef", "probe gcc dynamic", 57, {152: "probe", 32: "gcc", 156: "dynamic"}, {})
    assert seen == blocks.keys(), sorted(blocks.keys() - seen)
    return "\n".join(out + ["end Relr.Dynamic.Lto.Mir", ""])


def check(tmp):
    mir = tmp / "lto.mir"
    subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", "bald-lto-resolution",
                    "--", "--emit=mir=" + str(mir)], check=True, cwd=ROOT)
    body = re.search(r"^fn resolve_one\(.*?^\}\n", mir.read_text(), re.M | re.S)[0]
    assert sha256(body.encode()).hexdigest() == PIN, "resolve_one changed"
    code = project(body)
    assert code == (HERE / "DynLtoMir.lean").read_text(), "stale LTO resolution projection"
    changes = 0
    for m in re.finditer(r"switchInt\(.*?\) -> \[(.*?)\];", body):
        arms = re.findall(r"bb\d+", m[1])
        assert arms[0] != arms[-1]
        swap = m[1].replace(arms[0]+",", arms[-1]+",", 1).removesuffix(arms[-1]) + arms[0]
        altered = body[:m.start(1)] + swap + body[m.end(1):]
        assert project(altered) != code
        changes += 1
    print(f"LTO plugin MIR: 130 blocks and {changes} changed switches")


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
    codes = {k: v for k, v in re.findall(r"pub const LDPR_(\w+): c_int = (\d+);",
                                         (ROOT / "crates/bald-lto-abi/src/lib.rs").read_text())}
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
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--linker", type=Path)
    group.add_argument("--check", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        if args.check:
            check(Path(folder))
        else:
            rust(Path(folder))
            links(Path(folder), args.linker.resolve())
            subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "DynLtoReplay.lean", folder],
                           check=True)
