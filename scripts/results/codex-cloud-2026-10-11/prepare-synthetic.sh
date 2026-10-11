#!/bin/bash
# Regenerate the full benchmark environment on a fresh container. The
# perf work's fixtures previously lived partly in /tmp (which dies with
# the container) and partly in ad hoc home directories; this script makes
# every workload and byte-identity reference reproducible:
#
#   W1   $BENCH/w1        2000 synthetic C objects (many-objects regime)
#   MID  $BENCH/mid{9,61,201} same shape at small/mid sizes (pool-width
#                        regime: the measured optimum turns between 61
#                        and 201 inputs)
#   musl $BENCH/musl      one object + musl libc.a  (archive regime)
#   W5   $BENCH/cpp-dbg   300 C++ -g TUs, long mangled names
#   W7   $BENCH/fs        same TUs, -ffunction-sections -fdata-sections
#   CXXR $BENCH/cpp-rel   same C++ program without debug information (held out)
#   AR   $BENCH/archive-density 1200-member archive at 1/25/100% extraction
#   CSEC $BENCH/custom-sections  one object with 12,288 custom output sections
#   DSO  $BENCH/dso-rel   400 PIC C objects linked as a shared library
#   RG   $BENCH/rg/run-with  ripgrep release link captured by Wild (held out)
#   W6   $BENCH/mold-link.rsp     mold self-link (real 700-object link)
#   W8   $BENCH/mold-fs-link.rsp  same + --gc-sections
#   refs $BENCH/refs/     bald reference outputs for byte-identity checks
#
# References are generated with the CURRENT bald the first time only, and
# kept thereafter: the oracle is "identical across runs now, and
# byte-identical after future changes that claim output-preserving
# semantics". Re-running this script to add a workload must not overwrite
# them — pass BALD_REFRESH_REFS=1 to re-baseline on purpose.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REF=${BALD_REFERENCE:-/home/user/reference}
BENCH="$REF/bench"
mkdir -p "$BENCH"
log() { echo "==> $*"; }

# --- W1: synthetic C objects ---------------------------------------------
N=2000
if [ ! -f "$BENCH/w1/s$((N-1)).o" ]; then
    log "W1: generating $N C objects"
    mkdir -p "$BENCH/w1"
    for ((i = 0; i < N; i++)); do
        next=$((i + 1))
        if ((next < N)); then decl="extern int step$next(int);"; body="return step$next(x + val$i);"
        else decl=""; body="return x + val$i;"; fi
        cat > "$BENCH/w1/s$i.c" <<EOF
$decl
int val$i = 1;
static int h$i(int x) { int r = x; for (int j = 0; j < 10; j++) r = r * 31 + j; return r; }
int step$i(int x) { $body }
const char msg$i[] = "padding string for rodata content in object $i";
EOF
    done
    cat > "$BENCH/w1/main.c" <<'EOF'
extern int step0(int);
void _start(void) {
    long code = step0(1) & 63;
    __asm__ volatile("mov $60, %%rax; mov %0, %%rdi; syscall" :: "r"(code) : "rax", "rdi");
    __builtin_unreachable();
}
EOF
    ( cd "$BENCH/w1" && ls *.c | xargs -P "$(nproc)" -n 32 cc -c -O1 )
fi

# --- MID: the same call chain at small and mid sizes ----------------------
# The pool-width heuristic (bald/src/pool.rs) turns somewhere between 61 and
# 201 inputs, and W1 cannot show it: slicing a prefix off W1 does NOT link,
# because the chain's last object references a step that is not there. Each
# size therefore gets its own self-contained chain whose main returns a
# known exit code, so a run can verify the link actually worked — a failed
# link is fast and its timings look entirely plausible (round 132).
for MID in 9 61 201; do
    if [ ! -f "$BENCH/mid$MID/main.o" ]; then
        log "MID: generating $MID-object chain"
        mkdir -p "$BENCH/mid$MID"
        LAST=$((MID - 2))
        for ((i = 0; i <= LAST; i++)); do
            next=$((i + 1))
            if ((next <= LAST)); then body="extern int step$next(int); return step$next(x + $i);"
            else body="return x + $i;"
            fi
            printf 'int step%d(int x) { %s }\n' "$i" "$body" > "$BENCH/mid$MID/s$i.c"
        done
        cat > "$BENCH/mid$MID/main.c" <<'EOF'
extern int step0(int);
void _start(void) {
    long code = step0(1) & 63;
    __asm__ volatile("mov $60, %%rax; mov %0, %%rdi; syscall" :: "r"(code) : "rax", "rdi");
    __builtin_unreachable();
}
EOF
        ( cd "$BENCH/mid$MID" && ls *.c | xargs -P "$(nproc)" -n 32 cc -c -O1 )
    fi
done

# --- held-out archive extraction-density workloads -----------------------
# One archive is replayed with three mains that reference a uniformly-spaced
# 1%, 25%, or 100% of its members. These workloads are deliberately absent
# from pgo-corpus.sh: they measure whether archive optimisations generalise
# instead of scoring the profile on its own training data.
AR_MEMBERS=1200
mkdir -p "$BENCH/archive-density"
AR_COUNT=$(find "$BENCH/archive-density" -maxdepth 1 -name 'member*.o' 2>/dev/null | wc -l)
if [ "$AR_COUNT" -ne "$AR_MEMBERS" ] || [ ! -f "$BENCH/archive-density/libmembers.a" ] \
   || [ ! -f "$BENCH/archive-density/main01.o" ] || [ ! -f "$BENCH/archive-density/main25.o" ] \
   || [ ! -f "$BENCH/archive-density/main100.o" ]; then
    log "AR: generating $AR_MEMBERS independent archive members"
    mkdir -p "$BENCH/archive-density"
    uv run --managed-python --no-project python - "$BENCH/archive-density" "$AR_MEMBERS" <<'PYEOF'
import os, sys
d, n = sys.argv[1], int(sys.argv[2])
for i in range(n):
    with open(os.path.join(d, f"member{i:04d}.c"), "w") as f:
        f.write(f"int archive_member_{i:04d}(void) {{ return {(i * 17 + 3) & 255}; }}\n")
for label, count in (("01", n // 100), ("25", n // 4), ("100", n)):
    selected = [j * n // count for j in range(count)]
    lines = [f"int archive_member_{i:04d}(void);" for i in selected]
    lines += ["void _start(void) {", "  int result = 0;"]
    lines += [f"  result += archive_member_{i:04d}();" for i in selected]
    lines += [
        '  __asm__ volatile("mov $60, %%rax; mov %0, %%rdi; syscall" :: "r"((long)(result & 63)) : "rax", "rdi");',
        "  __builtin_unreachable();",
        "}",
    ]
    with open(os.path.join(d, f"main{label}.c"), "w") as f:
        f.write("\n".join(lines) + "\n")
    expected = sum((i * 17 + 3) & 255 for i in selected) & 63
    with open(os.path.join(d, f"main{label}.expected"), "w") as f:
        f.write(str(expected) + "\n")
PYEOF
    ( cd "$BENCH/archive-density" &&
      printf '%s\n' member*.c | TMPDIR=/tmp xargs -P "$(nproc)" -n 32 cc -c -O2 -fno-asynchronous-unwind-tables &&
      ar crs libmembers.a member*.o &&
      cc -c -O2 -fno-asynchronous-unwind-tables main01.c main25.c main100.c )
fi

# --- held-out custom-output-section workload -----------------------------
# Reld's sparse-part-map work exposed a useful adversarial shape: one input
# can contribute thousands of distinct orphan sections. Keep it held out of
# every PGO profile and explicitly disable GC in the scorecard so competitors
# cannot win by silently discarding the sections under test.
CUSTOM_SECTION_COUNT=12288
CUSTOM_SECTION_DIR="$BENCH/custom-sections"
mkdir -p "$CUSTOM_SECTION_DIR"
if [ ! -f "$CUSTOM_SECTION_DIR/custom-sections.o" ] \
   || [ "$(cat "$CUSTOM_SECTION_DIR/count" 2>/dev/null || true)" != "$CUSTOM_SECTION_COUNT" ]; then
    log "CSEC: generating $CUSTOM_SECTION_COUNT distinct allocated sections"
    uv run --managed-python --no-project python - "$CUSTOM_SECTION_DIR" "$CUSTOM_SECTION_COUNT" <<'PYEOF'
import os, sys

directory, count = sys.argv[1], int(sys.argv[2])
lines = [
    ".global _start",
    ".text",
    "_start:",
    "    mov $60, %rax",
    "    mov $23, %rdi",
    "    syscall",
]
for index in range(count):
    lines += [
        f'.section .bald_custom_{index:05d},"a",@progbits',
        f".quad {index}",
    ]
with open(os.path.join(directory, "custom-sections.s"), "w") as source:
    source.write("\n".join(lines) + "\n")
with open(os.path.join(directory, "count"), "w") as stamp:
    stamp.write(f"{count}\n")
PYEOF
    cc -c -o "$CUSTOM_SECTION_DIR/custom-sections.o" \
        "$CUSTOM_SECTION_DIR/custom-sections.s"
fi

# --- musl workload --------------------------------------------------------
if command -v musl-gcc >/dev/null 2>&1 && [ ! -f "$BENCH/musl/main.o" ]; then
    log "musl: compiling main.o"
    mkdir -p "$BENCH/musl"
    printf '#include <stdio.h>\nint main(void){ printf("hi\\n"); return 42; }\n' > "$BENCH/musl/main.c"
    musl-gcc -c -O1 -o "$BENCH/musl/main.o" "$BENCH/musl/main.c"
fi

# --- W5 / W7: C++ workload generator --------------------------------------
TUS=300
gen_cpp() {
    local dir="$1"
    mkdir -p "$dir"
    cat > "$dir/common.hpp" <<'EOF'
#pragma once
namespace deeply { namespace nested { namespace project { namespace infrastructure {
template <typename ValueType, int Dimension, bool EnableValidation>
struct GenericContainerImplementation {
    ValueType storage[Dimension];
    inline __attribute__((noinline)) ValueType accumulate_with_validation(ValueType seed) {
        ValueType acc = seed;
        for (int i = 0; i < Dimension; i++) { storage[i] = acc + i; acc += storage[i] ^ (acc >> 3); }
        return acc;
    }
};
template <typename T, int N>
inline __attribute__((noinline)) T polymorphic_transformation_kernel(T input) {
    GenericContainerImplementation<T, N, true> container;
    return container.accumulate_with_validation(input) + N;
}
}}}}
EOF
    uv run --managed-python --no-project python - "$dir" "$TUS" <<'PYEOF'
import sys
d, tus = sys.argv[1], int(sys.argv[2])
R = 12
def unit(i): return f"translation_unit_{i:03d}"
def routine(k): return f"exported_computation_routine_number_{k:02d}_with_extended_identifier"
for i in range(tus):
    nxt = (i + 1) % tus
    out = ['#include "common.hpp"']
    out.append("namespace deeply { namespace nested { namespace project { namespace %s {" % unit(nxt))
    for k in range(R):
        out.append(f"long {routine(k)}(long, unsigned);")
    out.append("const char* get_unit_description_string(int);")
    out.append("}}}}")
    out.append("namespace deeply { namespace nested { namespace project { namespace %s {" % unit(i))
    out.append('static const char* const local_description_strings[] = {"translation unit %03d description string alpha", "shared description string beta common to all units", "gamma"};' % i)
    out.append("const char* get_unit_description_string(int i) { return local_description_strings[((unsigned)i) %% 3]; }".replace("%%", "%"))
    for k in range(R):
        dim = 4 << (k % 6)
        out.append(f"long {routine(k)}(long x, unsigned depth) {{")
        out.append(f"    x ^= deeply::nested::project::infrastructure::polymorphic_transformation_kernel<long, {dim}>(x);")
        out.append(f"    if (depth) x += {unit(nxt)}::{routine((k + 1) % R)}(x >> 1, depth - 1) & 0xff;")
        out.append(f"    x ^= (long)({unit(i)}::get_unit_description_string((int)x)[0]);")
        out.append(f"    return x * {2 * k + 1};")
        out.append("}")
    out.append("}}}}")
    open(f"{d}/tu{i:03d}.cpp", "w").write("\n".join(out) + "\n")
start = ['#include "common.hpp"']
start.append("namespace deeply { namespace nested { namespace project { namespace %s {" % unit(0))
for k in range(R):
    start.append(f"long {routine(k)}(long, unsigned);")
start.append("}}}}")
start.append('extern "C" void _start() {')
start.append("    long r = 7;")
for k in range(R):
    start.append(f"    r ^= deeply::nested::project::{unit(0)}::{routine(k)}(r | {k + 3}, 500);")
start.append("    long code = (r ^ (r >> 7)) & 63;")
start.append('    __asm__ volatile("mov $60, %%rax; mov %0, %%rdi; syscall" :: "r"(code) : "rax", "rdi");')
start.append("    __builtin_unreachable();")
start.append("}")
open(f"{d}/start.cpp", "w").write("\n".join(start) + "\n")
PYEOF
}
if [ ! -f "$BENCH/cpp-dbg/tu299.cpp.o" ]; then
    log "W5: generating + compiling $TUS C++ TUs (-O2 -g)"
    gen_cpp "$BENCH/cpp-dbg"
    ( cd "$BENCH/cpp-dbg" && ls *.cpp | xargs -P "$(nproc)" -I{} g++ -c -O2 -g -fno-exceptions -fno-stack-protector -o {}.o {} )
fi
if [ ! -f "$BENCH/fs/tu299.cpp.o" ]; then
    log "W7: same TUs with -ffunction-sections -fdata-sections"
    gen_cpp "$BENCH/fs"
    ( cd "$BENCH/fs" && ls *.cpp | xargs -P "$(nproc)" -I{} g++ -c -O2 -g -fno-exceptions -fno-stack-protector -ffunction-sections -fdata-sections -o {}.o {} )
fi
mkdir -p "$BENCH/cpp-rel"
CXXR_COUNT=$(find "$BENCH/cpp-rel" -maxdepth 1 -name 'tu*.cpp.o' 2>/dev/null | wc -l)
if [ "$CXXR_COUNT" -ne "$TUS" ] || [ ! -f "$BENCH/cpp-rel/start.cpp.o" ]; then
    log "CXXR: same C++ program at -O2 without debug information"
    gen_cpp "$BENCH/cpp-rel"
    ( cd "$BENCH/cpp-rel" && ls *.cpp | TMPDIR=/tmp xargs -P "$(nproc)" -I{} \
        g++ -c -O2 -fno-exceptions -fno-stack-protector -o {}.o {} )
fi

# --- held-out shared-library workload ------------------------------------
# This is release C/PIC rather than another debug executable. Every global
# definition is reachable from score(), so the output validates dynamic
# symbol creation and PIC relocations rather than winning by dropping inputs.
DSO_OBJECTS=400
mkdir -p "$BENCH/dso-rel"
DSO_COUNT=$(find "$BENCH/dso-rel" -maxdepth 1 -name 'unit*.o' 2>/dev/null | wc -l)
if [ "$DSO_COUNT" -ne "$DSO_OBJECTS" ] || [ ! -f "$BENCH/dso-rel/score.o" ]; then
    log "DSO: generating $DSO_OBJECTS PIC release objects"
    mkdir -p "$BENCH/dso-rel"
    uv run --managed-python --no-project python - "$BENCH/dso-rel" "$DSO_OBJECTS" <<'PYEOF'
import os, sys
d, n = sys.argv[1], int(sys.argv[2])
for i in range(n):
    with open(os.path.join(d, f"unit{i:03d}.c"), "w") as f:
        f.write(f"unsigned dso_unit_{i:03d}(unsigned x) {{ return x * 33u + {i + 7}u; }}\n")
lines = [f"unsigned dso_unit_{i:03d}(unsigned);" for i in range(n)]
lines += ["unsigned score(void) {", "  unsigned x = 11u;"]
lines += [f"  x = dso_unit_{i:03d}(x);" for i in range(n)]
lines += ["  return x;", "}"]
with open(os.path.join(d, "score.c"), "w") as f:
    f.write("\n".join(lines) + "\n")
x = 11
for i in range(n):
    x = (x * 33 + i + 7) & 0xffffffff
with open(os.path.join(d, "score.expected"), "w") as f:
    f.write(str(x) + "\n")
PYEOF
    ( cd "$BENCH/dso-rel" && ls *.c | TMPDIR=/tmp xargs -P "$(nproc)" -n 32 \
        cc -c -O2 -fPIC -fno-asynchronous-unwind-tables )
fi

