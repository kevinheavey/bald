"""Link /GL files that share a header with a static inline function that has a table, as HarfBuzz's `hb_popcount8`.

Each file has its own table of the same name, and C2 does not say which one a debug section is about."""
import os
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path.cwd()
HEADER = """static inline unsigned count_bits(unsigned char v) {
    static const unsigned char table[16] = {0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4};
    return table[v & 15] + table[v >> 4];
}
struct Pair { int a, b; };
static inline int look(unsigned v) {
    static const Pair pairs[4] = {{1, 2}, {3, 4}, {5, 6}, {7, 8}};
    static int calls;
    return pairs[v & 3].a * pairs[v >> 2 & 3].b + ++calls;
}
"""
UNIT = """#include "table.h"
struct Own{n} {{ int first[{n}]; int second; }};
static Own{n} own{n};
unsigned fill{n}(const unsigned char *data, unsigned count) {{
    unsigned sum = 0;
    for (unsigned i = 0; i < count; i++) sum += {body};
    own{n}.second += sum;
    return own{n}.second;
}}
"""
MAIN = "#include <stdio.h>\n{declare}\nint main(int count, char **) {{ unsigned char d[3] = {{(unsigned char)count, 7, 255}}; unsigned s = 0; {call} printf(\"%u\\n\", s); return 0; }}\n"
BODIES = {"count": "count_bits(data[i])", "look": "look(data[i])", "both": "count_bits(data[i]) + look(data[i])", "none": "data[i]",
          "large": "count_bits(data[i])"}
CASES = {"both files": ("both", "both"), "one of each": ("count", "look"), "not the first": ("none", "both", "none"),
         "the last two": ("none", "count", "both"), "many": ("both", "none", "count", "look", "both"),
         # More sections than 16 bits can count.
         "large": ("large", "large", "both")}
# Four sections each: code, symbols, and two for unwinding.
LARGE = """__declspec(noinline) unsigned large{n}_{i}(unsigned v) {{ static const int list[3] = {{{i}, {n}, 5}}; sink(&v); return count_bits((unsigned char)v) + list[v % 3]; }}
"""


def run(*command):
    done = subprocess.run([str(c) for c in command], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900)
    return done.returncode, [r for r in done.stdout.decode(errors="replace").splitlines() if r.strip()]


def main():
    linkers, failed = {"link": os.environ["REAL_LINK"], "bald": os.environ["BALD"]}, 0
    Path("table.h").write_text(HEADER)
    for i, (case, bodies) in enumerate(CASES.items()):
        numbers = range(1, len(bodies)+1)
        units = [f"case{i}_{n}.cpp" for n in numbers]
        for n, body in zip(numbers, bodies):
            text = UNIT.format(n=n, body=BODIES[body])
            if body == "large":
                text += "void sink(unsigned *);\n" + "".join(LARGE.format(n=n, i=k) for k in range(9000))
                text += f"unsigned (*all{n}[])(unsigned) = {{{', '.join(f'large{n}_{k}' for k in range(9000))}}};\n"
                text += f"unsigned every{n}(unsigned v) {{ return all{n}[v % 9000](v); }}\n"
            Path(units[n-1]).write_text(text)
        Path(f"main{i}.cpp").write_text(MAIN.format(declare="".join(f"unsigned fill{n}(const unsigned char *, unsigned);" for n in numbers),
                                                    call="".join(f"s += fill{n}(d, 3);" for n in numbers)))
        if case == "large":
            with Path(f"main{i}.cpp").open("a") as main:
                main.write("void sink(unsigned *v) { *v += 1; }\nunsigned every1(unsigned), every2(unsigned);\n"
                           "extern \"C\" __declspec(dllexport) unsigned both(unsigned v) { return every1(v) + every2(v); }\n")
        for j, how in enumerate((("/O2",), ("/Od",), ("/O2", "/Gw"))):
            if case == "large" and j:
                continue
            code, out = run("cl", "/nologo", "/c", "/GL", "/MD", "/Z7", *how, f"main{i}.cpp", *units)
            print(f"{case}, {' '.join(how)}:", *(out if code else ()))
            objects, seen = [f"main{i}.obj", *(u.replace(".cpp", ".obj") for u in units)], {}
            # C2's object, to look at: an incremental link keeps it.
            run(linkers["link"], "/nologo", "/ltcg:incremental", "/debug", "/opt:ref", f"/ltcgout:t{i}{j}.iobj", f"/out:t{i}{j}.exe",
                f"/pdb:t{i}{j}.pdb", *objects)
            for name, linker in linkers.items():
                exe = HERE / f"t{i}{j}{name}.exe"
                code, out = run(linker, "/nologo", "/ltcg", "/debug", "/opt:ref", "/opt:icf", "/incremental:no", f"/out:{exe}",
                                f"/pdb:{exe.with_suffix('.pdb')}", *objects)
                print(f"    {name}: {code}", *out[:4], run(exe) if code == 0 else "")
                seen[name] = (code, run(exe) if code == 0 else None)
            failed += seen["link"] != seen["bald"]
            if case == "large":
                count = struct.unpack_from("<I", Path(f"t{i}{j}.iobj").read_bytes(), 44)[0]
                print(f"    {count} sections")
                failed += count < 0x10000
    return failed


if __name__ == "__main__":
    sys.exit(main())
