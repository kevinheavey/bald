#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Differential fuzzing of WebAssembly symbol resolution against wasm-ld.

Each seed generates 3-7 C/C++ units that disagree about four functions and a
datum: signatures, weak and hidden attributes, import_name/import_module,
export_name, calls versus address-taking, C++ COMDATs, and bitcode
(-flto, -flto=thin) versus native objects. The units are placed directly,
in archives that extract one another mid-parse, in --start-lib groups and
under --whole-archive, in a random order, and linked by Bald and by the
pinned wasm-ld in one of: plain, --export-all, --allow-undefined, -pie with
--unresolved-symbols=import-dynamic, -shared, --no-gc-sections or --entry,
with random -u, --export and --wrap.

The two links must agree on success, on the sorted imports (with their
types) and exports, and on what every use_* export does under Node, whose
imported print_i logs its argument.

    difftest-wasm-resolution.py [--seeds A-B] [--jobs N] [--work DIR] [--bald PATH] [--clang PATH]
    difftest-wasm-resolution.py --reduce SEED [--work DIR] ...
    difftest-wasm-resolution.py --replay --work DIR [--bald PATH]
    difftest-wasm-resolution.py --summary --work DIR

Findings stay in WORK/seed-N with a replay.sh; agreeing cases are removed.
--reduce shrinks a kept finding's arguments and sources while it still
fails the same way. --replay relinks every kept finding with the current
Bald, removes those that now agree and reports the rest; --summary prints
each kept finding compactly (arguments, sources, archives and the first
differences) for triage. Cases where wasm-ld crashes, writes a module that does
not validate, or refuses a relocation against an undefined symbol that Bald
can link are wasm-ld's faults and are counted, not reported. Needs a clang
with the wasm32 target, llvm-ar beside it, and node. --clang defaults to
$CLANG, then clang on PATH: use the reference wasm-ld's LLVM release, as
an older clang's bitcode can compile differently (undefined behaviour in a
generated case then shows as a difference).
"""
import argparse
import difflib
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from reference_lld import reference_lld

ROOT = Path(__file__).resolve().parent.parent

# Imports (with types) and exports, sorted, then each use_* export's effect.
SUMMARY_JS = r"""
const fs=require('fs');const b=fs.readFileSync(process.argv[2]);let p=8;
function leb(){let r=0,s=0,x;do{x=b[p++];r+=(x&0x7f)*2**s;s+=7}while(x&0x80);return r}
function str(){const l=leb();const s=b.slice(p,p+l).toString();p+=l;return s}
const types=[];const imps=[];const exps=[];
while(p<b.length){const id=b[p++];const n=leb();const e=p+n;
 if(id==1){const c=leb();for(let i=0;i<c;i++){p++;const np=leb();const ps=[];for(let j=0;j<np;j++)ps.push(b[p++].toString(16));
  const nr=leb();const rs=[];for(let j=0;j<nr;j++)rs.push(b[p++].toString(16));types.push(ps.join(',')+'->'+rs.join(','))}}
 else if(id==2){const c=leb();for(let i=0;i<c;i++){const m=str(),f=str();const k=b[p++];let d='';
  if(k==0){d='func '+types[leb()]}else if(k==3){d='global '+b[p++].toString(16)+' mut='+b[p++]}
  else if(k==4){p++;d='tag '+leb()}else if(k==2){const fl=leb();d='mem';leb();if(fl&1)leb()}
  else if(k==1){p++;const fl=leb();d='table';leb();if(fl&1)leb()}
  imps.push('import '+m+' '+f+' '+d)}}
 else if(id==7){const c=leb();for(let i=0;i<c;i++){const f=str();const k=b[p++];leb();exps.push('export '+f+' '+k)}}
 p=e}
imps.sort();exps.sort();console.log(imps.join('\n'));console.log(exps.join('\n'));
let m;try{m=new WebAssembly.Module(b)}catch(e){console.log('INVALID');process.exit(0)}
const imp={};
for(const d of WebAssembly.Module.imports(m)){imp[d.module]=imp[d.module]||{};
 if(d.kind==='function')imp[d.module][d.name]=(...a)=>{console.log('call',d.module,d.name,...a.map(String));return 0;};
 else if(d.kind==='memory')imp[d.module][d.name]=new WebAssembly.Memory({initial:256,maximum:65536});
 else if(d.kind==='table')imp[d.module][d.name]=new WebAssembly.Table({initial:64,element:'anyfunc'});
 else if(d.kind==='global')imp[d.module][d.name]=new WebAssembly.Global({value:'i32',
  mutable:d.module.startsWith('GOT')||d.name=='__stack_pointer'},d.name=='__stack_pointer'?65536:(d.name=='__memory_base'?1024:0));
}
let i;try{i=new WebAssembly.Instance(m,imp)}catch(e){console.log('INSTFAIL',e.message.slice(0,60));process.exit(0)}
try{if(i.exports.__wasm_apply_data_relocs)i.exports.__wasm_apply_data_relocs()}catch(e){}
try{if(i.exports.__wasm_call_ctors)i.exports.__wasm_call_ctors()}catch(e){}
for(const f of Object.keys(i.exports).filter(x=>x.startsWith('use_')).sort()){
 try{console.log(f,'=>',String(i.exports[f]()))}catch(e){console.log(f,'trap',
  e.message.includes('null')||e.message.includes('uninitialized')?'null':e.message.includes('signature')?'sig':e.message.slice(0,30))}}
"""

FN = ["f", "g", "h", "k"]
SIGS = [("int", "int x", "x", "3"), ("long long", "long long x", "(int)x", "3"), ("int", "void", "0", ""), ("void", "int x", "", "3")]


def generate(seed, d, clang, ar):
    """Write seed's units and archives into `d`; return the link arguments.

    `d/build` records the commands, so --reduce can rebuild edited sources.
    The random draws are in a fixed order: a seed names the same case.
    """
    R = random.Random(seed)
    build = []

    def run(cmd):
        subprocess.run(cmd, check=True, cwd=d)
        build.append(cmd)

    mode = R.choice(["plain", "plain", "exportall", "allowundef", "pie", "shared", "nogc", "entry"])
    pic = mode in ("pie", "shared")
    units = []
    for i in range(R.randint(3, 7)):
        cpp = R.random() < 0.25
        src = ["#ifdef __cplusplus\nextern \"C\" {\n#endif", "void print_i(int);"]
        sig = {nm: (SIGS[0] if R.random() < 0.8 else R.choice(SIGS[1:])) for nm in FN}
        isdef = {nm: R.random() < 0.35 for nm in FN}

        def callx(nm, a):
            ret, par, _, _ = sig[nm]
            e = f"{nm}({'' if par == 'void' else a})"
            return f"({e},0)" if ret == "void" else f"(int){e}"

        for nm in FN:
            ret, par, _, _ = sig[nm]
            if isdef[nm]:
                src.append(f"{ret} {nm}({par});")
                continue
            attrs = []
            if R.random() < 0.25:
                attrs.append("weak")
            if R.random() < 0.1:
                attrs.append('visibility("hidden")')
            if R.random() < 0.15:
                attrs.append(f'import_module("{R.choice(["env", "m1"])}")')
            if R.random() < 0.15:
                attrs.append(f'import_name("{R.choice(FN + ["z"])}")')
            a = f"__attribute__(({','.join(attrs)})) " if attrs else ""
            src.append(f"{a}{ret} {nm}({par});")
        for nm in FN:
            ret, par, _, _ = sig[nm]
            if isdef[nm]:
                attrs = []
                if R.random() < 0.65:
                    attrs.append("weak")
                if R.random() < 0.15:
                    attrs.append('visibility("hidden")')
                if R.random() < 0.1:
                    attrs.append(f'export_name("{nm}_x")')
                a = f"__attribute__(({','.join(attrs)})) " if attrs else ""
                callee = R.choice([c for c in FN if c != nm] + [None, None])
                body = callx(callee, "2") + "+" if callee else ""
                value = i * 100 + FN.index(nm)
                if ret == "void":
                    src.append(f"{a}void {nm}({par}){{ print_i({body}{value}); }}")
                else:
                    src.append(f"{a}{ret} {nm}({par}){{ return {body}{value}; }}")
            how = R.choice(["call", "addr", "both", "none", "none"])
            body = []
            if how in ("call", "both"):
                body.append(f"print_i({callx(nm, '3')});")
            if how in ("addr", "both"):
                body.append(f"{{ {ret} (*volatile p)({par}) = {nm}; print_i(p!=0); }}")
            if body:
                src.append(f"void use_{nm}_{i}(void){{ {' '.join(body)} }}")
        r = R.random()
        if r < 0.3:
            src.append(f"{'__attribute__((weak)) ' if R.random() < 0.7 else ''}int dv = {i + 7};")
        elif r < 0.6:
            src.append(f"{'__attribute__((weak)) ' if R.random() < 0.3 else ''}extern int dv;")
            src.append(f"void use_dv_{i}(void){{ print_i(&dv!=0); if(&dv) print_i(dv); }}")
        src.append("#ifdef __cplusplus\n}\n#endif")
        if cpp:
            K = i * 1000
            src.append(f"inline __attribute__((noinline)) int ci(int x){{ return x+{K}; }}")
            src.append(f"template<int N> __attribute__((noinline)) int ct(int x){{ return x*N+{K}; }}")
            src.append(f"extern \"C\" void use_ci_{i}(void){{ print_i(ci(1)); print_i(ct<3>(2)); }}")
        ext = "cc" if cpp else "c"
        (d / f"u{i}.{ext}").write_text("\n".join(src) + "\n")
        kind = R.choice(["obj", "obj", "obj", "lto", "thin"])
        cmd = [clang, "--target=wasm32-unknown-unknown", "-O1", "-w", "-fno-exceptions"] + (["-fPIC"] if pic else [])
        cmd += {"lto": ["-flto"], "thin": ["-flto=thin"]}.get(kind, [])
        run(cmd + ["-c", f"u{i}.{ext}", "-o", f"u{i}.o"])
        units.append(i)
    places = {i: R.choice(["direct", "direct", "A", "A", "B", "C", "grp", "whole"]) for i in units}
    if all(places[i] != "direct" for i in units):
        places[units[0]] = "direct"
    for lib in "ABC":
        members = [i for i in units if places[i] == lib]
        if members:
            R.shuffle(members)
            run([ar, "rcs", f"lib{lib}.a"] + [f"u{i}.o" for i in members])
    whole = [i for i in units if places[i] == "whole"]
    if whole:
        run([ar, "rcs", "libW.a"] + [f"u{i}.o" for i in whole])
    items = []
    for i in units:
        if places[i] == "direct":
            items.append([f"u{i}.o"])
        if places[i] == "grp":
            items.append(["--start-lib", f"u{i}.o", "--end-lib"])
    items += [[f"lib{lib}.a"] for lib in "ABC" if any(places[i] == lib for i in units)]
    if whole:
        items.append(["--whole-archive", "libW.a", "--no-whole-archive"])
    R.shuffle(items)
    extra = ["--no-entry"]
    if mode == "exportall":
        extra += ["--export-all", "--allow-undefined"]
    elif mode == "allowundef":
        extra += ["--allow-undefined"]
    elif mode == "pie":
        extra = ["-pie", "--experimental-pic", "--no-entry", "--unresolved-symbols=import-dynamic"]
    elif mode == "shared":
        extra = ["-shared", "--experimental-pic"]
    elif mode == "nogc":
        extra += ["--no-gc-sections", "--allow-undefined"]
    elif mode == "entry":
        extra = [f"--entry=use_{R.choice(FN)}_{R.choice(units)}", "--allow-undefined"]
    if R.random() < 0.3:
        extra += ["-u", R.choice(FN + ["dv", "ci"])]
    if R.random() < 0.2:
        extra += [f"--export={R.choice(FN + ['dv'])}"]
    if R.random() < 0.15:
        extra += [f"--wrap={R.choice(FN)}"]
    exports = [f"--export-if-defined=use_{nm}_{i}" for nm in FN + ["dv", "ci"] for i in units]
    (d / "build").write_text("".join(" ".join(c) + "\n" for c in build))
    return [x for item in items for x in item] + extra + exports


def link(command, d, output):
    try:
        # bald's output cache would answer for an earlier bald build.
        env = {**os.environ, "BALD_CACHE": "0"}
        result = subprocess.run(command + ["-o", output], cwd=d, env=env, capture_output=True, text=True, timeout=60)
    except subprocess.TimeoutExpired:
        return None, "timed out"
    (d / f"{output}.err").write_text(result.stderr)
    return result.returncode, result.stderr


def summary(d, wasm, node):
    try:
        out = subprocess.run([node, "summary.js", wasm], cwd=d, capture_output=True, text=True, timeout=20).stdout
    except subprocess.TimeoutExpired:
        out = "TIMEOUT\n"
    (d / f"{wasm}.out").write_text(out)
    return out


def classify(d, args, tools):
    """'agree', a wasm-ld fault ('reference ...'), or a finding."""
    (d / "summary.js").write_text(SUMMARY_JS)
    rb, bald_err = link([tools.bald, "-flavor", "wasm", "--no-incremental"] + args, d, "b.wasm")
    rr, lld_err = link([tools.wasm_ld] + args, d, "r.wasm")
    if rb is None or rb < 0 or rb > 1:
        return f"bald crash or hang (status {rb})"
    if rr is None or rr < 0 or rr > 1:
        return "reference crash"
    if rb == 0 and rr == 1 and "is not supported against an undefined symbol" in lld_err:
        return "reference refuses a relocation"
    if rb != rr:
        return f"exit status bald={rb} wasm-ld={rr}"
    if rb != 0:
        return "agree"
    r, b = summary(d, "r.wasm", tools.node), summary(d, "b.wasm", tools.node)
    if "INVALID" in r.splitlines():
        return "reference output does not validate"
    return "agree" if r == b else "different imports, exports or behaviour"


def replay_script(tools):
    return (f"#!/bin/sh\n# Relink with both linkers and compare: diff r.wasm.out b.wasm.out\ncd \"$(dirname \"$0\")\"\n"
            f"BALD_CACHE=0 {tools.bald} -flavor wasm --no-incremental $(cat args) -o b.wasm; echo bald: $?\n"
            f"{tools.wasm_ld} $(cat args) -o r.wasm; echo wasm-ld: $?\n"
            f"{tools.node} summary.js r.wasm > r.wasm.out; {tools.node} summary.js b.wasm > b.wasm.out\n"
            "diff r.wasm.out b.wasm.out && echo same\n")


def run_seed(seed, tools, work):
    d = work / f"seed-{seed}"
    shutil.rmtree(d, ignore_errors=True)
    d.mkdir(parents=True)
    try:
        args = generate(seed, d, tools.clang, tools.ar)
    except subprocess.CalledProcessError as error:
        return seed, f"generator failed: {error}"
    (d / "args").write_text(" ".join(args))
    verdict = classify(d, args, tools)
    if verdict == "agree" or verdict.startswith("reference"):
        shutil.rmtree(d)
    else:
        (d / "replay.sh").write_text(replay_script(tools))
        (d / "replay.sh").chmod(0o755)
        (d / "verdict").write_text(verdict + "\n")
    return seed, verdict


def reduce(seed, tools, work):
    """Delta-debug a kept finding: drop arguments, then source lines."""
    d = work / f"seed-{seed}"
    want = (d / "verdict").read_text().strip()

    def holds():
        for archive in d.glob("*.a"):
            archive.unlink()
        for line in (d / "build").read_text().splitlines():
            if subprocess.run(line.split(), cwd=d, capture_output=True).returncode:
                return False
        return classify(d, (d / "args").read_text().split(), tools) == want

    assert holds(), f"seed {seed} no longer fails with {want!r}"
    args = (d / "args").read_text().split()
    changed = True
    while changed:
        changed = False
        i = 0
        while i < len(args):
            for n in (3, 1):
                if args[i] == "--start-lib" and n == 1:
                    continue
                candidate = args[:i] + args[i + n:]
                (d / "args").write_text(" ".join(candidate))
                if holds():
                    args, changed = candidate, True
                    break
            else:
                i += 1
        (d / "args").write_text(" ".join(args))
        for source in sorted(p for p in d.iterdir() if re.fullmatch(r"u\d+\.cc?", p.name)):
            lines = source.read_text().split("\n")
            j = 0
            while j < len(lines):
                line = lines[j]
                if line.startswith("#") or line in ("}", "extern \"C\" {", "") or "print_i(int)" in line:
                    j += 1
                    continue
                source.write_text("\n".join(lines[:j] + lines[j + 1:]))
                if holds():
                    lines, changed = lines[:j] + lines[j + 1:], True
                else:
                    j += 1
            source.write_text("\n".join(lines))
    holds()
    print(f"seed {seed}: {want}\n  {' '.join(args)}\n  sources in {d}")


def kept(work):
    """The seeds WORK holds findings for, in seed order."""
    seeds = (int(p.name.removeprefix("seed-")) for p in work.glob("seed-*") if (p / "verdict").exists())
    return sorted(seeds)


def replay(tools, work):
    """Relink each kept finding with the current Bald; drop those that agree."""
    open_findings = 0
    for seed in kept(work):
        d = work / f"seed-{seed}"
        verdict = classify(d, (d / "args").read_text().split(), tools)
        if verdict == "agree" or verdict.startswith("reference"):
            shutil.rmtree(d)
            print(f"seed {seed}: fixed ({verdict})", flush=True)
        else:
            (d / "verdict").write_text(verdict + "\n")
            open_findings += 1
            print(f"seed {seed}: {verdict}", flush=True)
    print(f"{open_findings} findings remain in {work}")
    return 1 if open_findings else 0


def summarize(work):
    """Print each kept finding in a few lines: what a reader needs to triage it."""
    boilerplate = re.compile(r'#|}$|extern "C" \{|.*print_i\(int\)|$')
    for seed in kept(work):
        d = work / f"seed-{seed}"
        print(f"######## {seed}: {(d / 'verdict').read_text().strip()}")
        print("ARGS:", (d / "args").read_text().replace("--export-if-defined=", "").strip())
        build = (d / "build").read_text().splitlines()
        for source in sorted(p for p in d.iterdir() if re.fullmatch(r"u\d+\.cc?", p.name)):
            body = [line for line in source.read_text().splitlines() if not boilerplate.match(line)]
            if not body:
                continue
            command = next((line for line in build if f" {source.name} " in line), "")
            flags = " ".join(f for f in ("-fPIC", "-flto=thin", "-flto") if f" {f} " in f"{command} ")
            print(f"-- {source.name} [{flags}]", *body, sep="\n")
        for line in build:
            if " rcs " in line:
                print("AR:", line.split(" rcs ", 1)[1])
        r, b = d / "r.wasm.out", d / "b.wasm.out"
        if r.exists() and b.exists():
            diff = difflib.unified_diff(r.read_text().splitlines(), b.read_text().splitlines(), "wasm-ld", "bald", n=0, lineterm="")
            for line in [line for line in diff if line[:1] in "+-" and line[:3] not in ("---", "+++")][:6]:
                print(("wasm-ld: " if line[0] == "-" else "bald:    ") + line[1:])
        for err in ("r.wasm.err", "b.wasm.err"):
            if (d / err).exists():
                for line in [line for line in (d / err).read_text().splitlines() if "error" in line][:3]:
                    print(line[:220])
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--seeds", default="1-200", help="an inclusive range A-B (default 1-200)")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    parser.add_argument("--work", type=Path, help="where findings stay (default: a new temporary directory)")
    parser.add_argument("--bald", default=str(ROOT / "target" / "release" / "bald"))
    parser.add_argument("--clang", default=os.environ.get("CLANG") or shutil.which("clang") or "clang")
    parser.add_argument("--reduce", type=int, metavar="SEED", help="shrink WORK/seed-SEED and stop")
    parser.add_argument("--replay", action="store_true", help="relink WORK's findings, dropping fixed ones")
    parser.add_argument("--summary", action="store_true", help="print WORK's findings for triage")
    options = parser.parse_args()
    if (options.replay or options.summary) and not options.work:
        sys.exit("--replay and --summary need the --work directory that kept the findings")
    if options.summary:
        return summarize(options.work.resolve())
    ar = shutil.which("llvm-ar", path=str(Path(options.clang).resolve().parent)) or shutil.which("llvm-ar")
    node = shutil.which("node")
    if not ar or not node:
        sys.exit("needs llvm-ar (beside clang or on PATH) and node")
    tools = argparse.Namespace(bald=os.path.abspath(options.bald), wasm_ld=reference_lld("wasm-ld"),
                               clang=options.clang, ar=ar, node=node)
    if options.reduce is not None:
        if not options.work:
            sys.exit("--reduce needs the --work directory that kept the finding")
        return reduce(options.reduce, tools, options.work.resolve())
    if options.replay:
        return replay(tools, options.work.resolve())
    work = (options.work or Path(tempfile.mkdtemp(prefix="bald-wasm-resolution-"))).resolve()
    first, last = (int(n) for n in options.seeds.split("-"))
    counts, findings = {}, []
    with ThreadPoolExecutor(options.jobs) as pool:
        for seed, verdict in pool.map(lambda s: run_seed(s, tools, work), range(first, last + 1)):
            counts[verdict] = counts.get(verdict, 0) + 1
            if verdict != "agree" and not verdict.startswith("reference"):
                findings.append(seed)
                print(f"seed {seed}: {verdict}", flush=True)
    for verdict, count in sorted(counts.items()):
        print(f"{count:6} {verdict}")
    if findings:
        print(f"{len(findings)} findings in {work} (replay.sh in each; --reduce SEED --work {work})")
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())
