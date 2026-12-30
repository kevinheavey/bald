"""Order of initializers when archive members are loaded for data under tentative names."""
import os, re, subprocess, sys
from pathlib import Path
work = Path(sys.argv[1]); work.mkdir(parents=True, exist_ok=True); os.chdir(work)
LINKERS = [l.split() for l in sys.argv[2:]]
MAC = sys.platform == "darwin"
ARCH = os.uname().machine if MAC else "arm64"
sdk = subprocess.check_output(["xcrun","--show-sdk-path"], text=True).strip() if MAC else os.environ["SDK"]
AR = ["ar", "rcs"] if MAC else ["llvm-ar", "--format=darwin", "rcs"]
def data(var, *needs, commons=()):   # data for a tentative name, and needs others
    return (*needs, ), var, commons
def source(name, var, needs, commons):
    s = 'int printf(const char *, ...); __attribute__((constructor)) static void ctor_%s(void) { printf("%s "); }\n' % (name, name)
    s += f"int fn_{name}(void) {{ return 1; }}\n"
    if var: s += f"int {var} = 5;\n"
    for n in needs: s += f"int fn_{n}(void); int (*use_{name}_{n})(void) = fn_{n};\n"
    for c in commons: s += f"int {c}; int *at_{name}_{c} = &{c};\n"
    return s
# object: (data it has, functions of objects it needs, its tentative names)
O = {"main": (None, (), ("v",)), "main2": (None, (), ("v", "w")), "plain": (None, ("d",), ()), "both": (None, ("n",), ("v",)),
     "other": (None, (), ()), "d": ("v", ("n",), ()), "n": (None, (), ()), "e": ("w", ("m",), ()), "m": (None, (), ()),
     "dd": ("v", ("nn",), ()), "nn": (None, ("mm",), ()), "mm": (None, (), ()), "dw": ("v", ("n",), ("w",)), "dt": ("v", ("n", "m"), ()),
     "nw": (None, (), ("w",)), "dn": ("v", ("nw",), ())}
for name, (var, needs, commons) in O.items():
    text = source(name, var, needs, commons)
    if name in ("main", "main2", "plain", "both"): text += "int main(void) { return 0; }\n"
    Path(name + ".c").write_text(text)
subprocess.check_call(["clang", *([] if MAC else ["--target=arm64-apple-macos13.0"]), "-mmacos-version-min=13.0", "-arch", ARCH, "-O1", "-fcommon", "-c", *(n + ".c" for n in O)] if MAC
    else ["clang", "--target=arm64-apple-macos13.0", "-O1", "-fcommon", "-c", *(n + ".c" for n in O)])
CASES = ["main [d n]", "main [n d]", "[d n] main", "[n d] main", "main [d] [n]", "main [n] [d]", "[n] main [d]", "[d] main [n]",
  "main [d n] other", "main [n d] other", "main2 [d n e m]", "main2 [e m d n]", "main2 [m e n d]", "main2 [n m e d]", "main2 [d e] [m n]",
  "main [dd nn mm]", "main [mm nn dd]", "main [nn mm dd]", "main [dw e n m]", "main [m n e dw]", "main [e m dw n]",
  "main [dt n m]", "main [dt m n]", "main [m n dt]", "both [d n]", "both [n d]", "plain [d n]", "plain [n d]",
  "main [dn nw e m]", "main [m e nw dn]", "[m e] main [nw dn]", "[dw e n m] main", "[m n e dw] main", "main [dw e] other [n m]", "main [m n] other [e dw]"]
for case in CASES:
    args = []
    for i, part in enumerate(re.findall(r"\[[^]]*\]|\S+", case)):
        if part[0] == "[":
            a = f"lib{i}.a"; Path(a).unlink(missing_ok=True)
            subprocess.check_call([*AR, a, *(p + ".o" for p in part[1:-1].split())]); args.append(a)
        else: args.append(part + ".o")
    out = []
    for l in LINKERS:
        r = subprocess.run([*l, "-arch", ARCH, "-platform_version", "macos", "13.0", "13.0", "-syslibroot", sdk, *args, "-lSystem", "-o", "out"], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if r.returncode: out.append("error " + r.stdout[:200]); continue
        if MAC: out.append(subprocess.check_output(["./out"], text=True).strip())
        else:
            names = {int(a, 16): n for a, n in re.findall(r"^(\w+) t _ctor_(\w+)", subprocess.check_output(["llvm-nm", "out"], text=True), re.M)}
            dump = subprocess.check_output(["llvm-objdump", "-s", "--section=__init_offsets", "--section=__mod_init_func", "out"], text=True, stderr=subprocess.DEVNULL)
            lines = [l for l in dump.splitlines() if l.startswith(" ")]
            words = [w for line in lines for w in line.split("  ")[0].split()[1:]]
            if "__mod_init_func" in dump: words = words[::2]
            out.append(" ".join(names.get(0x100000000 + int.from_bytes(bytes.fromhex(w), "little"), w) for w in words))
    print(f"{case:28}| " + " | ".join(f"{o:16}" for o in out))
