"""Compare real glibc startup and repeated PLT calls with the mixed verifier."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from dyn_guest import A64, ARM, PPC, RV, SH, TARGETS as EXTRA, tool_env, write_report
from dyn_guest_rtld import SYSTEM
from dyn_portable_live import TARGETS
from link_probe import build_probe
from dyn_parity import write_object


PROVIDER = r"""
typedef unsigned long W;
W item[2] = {891, 678};
__thread W thread = 3456;
static volatile W started, resolutions;
__attribute__((constructor)) void hook(void) { started += 17; }
W implementation(void) {
    W old = started;
    started += 2;
    return old + item[0] + 1024*resolutions;
}
#if USE_IFUNC
static __attribute__((used)) W (*resolve(void))(void) { resolutions++; return implementation; }
W choose(void) __attribute__((ifunc("resolve")));
#else
W choose(void) { return implementation(); }
#endif
"""

DRIVER = r"""
typedef unsigned long W;
typedef struct { W key,value; } Dyn;
typedef struct Map { W bias; const char *name; Dyn *dyn; struct Map *next; } Map;
typedef struct { int version; Map *head; } Debug;
extern Dyn _DYNAMIC[] __attribute__((visibility("hidden")));
extern W *const copy_addr;
extern __thread W thread __attribute__((tls_model("initial-exec")));
extern W choose(void);
static W out[20];

#ifdef __m68k__
extern W *thread_address(void);
extern W *get_tp(void);
#define thread (*thread_address())
#endif

static W tp(void) {
#if defined(__m68k__)
    return (W)get_tp();
#elif defined(__sh__)
    W v;
    __asm__("stc gbr,%0" : "=r"(v));
    return v;
#else
    return (W)__builtin_thread_pointer();
#endif
}

/* glibc may have adjusted each pointer tag in place at startup. */
static void tls_record(Map *provider) {
    W table = 0, size = 0, stride = 0;
    for (Dyn *d = provider->dyn; d->key; d++) {
        if (d->key == 7 || d->key == 17) table = d->value;
        if (d->key == 8 || d->key == 18) size = d->value;
        if (d->key == 9 || d->key == 19) stride = d->value;
    }
    if (!table || !stride) return;
    if (table < provider->bias) table += provider->bias;
    for (W off = 0; off < size; off += stride) {
        W *r = (W *)(table+off);
        W *target = (W *)(provider->bias+r[0]);
        W kind = r[1] & (sizeof(W)==8 ? 0xffffffffu : 0xffu);
        if (kind == DTPMOD) out[18] = *target;
        if (kind == DTPOFF) out[19] = *target;
        if (TLSDESC && kind == TLSDESC) {
            out[10] = target[0];
            out[11] = target[1];
        }
    }
}

W *run(void) {
    Debug *debug = 0;
    volatile W *slot = 0;
    for (Dyn *d = _DYNAMIC; d->key; d++) {
        if (d->key == 21) debug = (Debug *)d->value;
        if (d->key == 23) slot = (volatile W *)*(W *)d->value;
    }
    for (Map *m = debug->head; m; m = m->next) {
        const char *n = m->name;
        if (!n) continue;
        for (const char *s=n; *s; s++) if (*s == '/') n=s+1;
        if (n[0] == 'p' && n[1] == 'r' && n[2] == 'o' && n[3] == 'v') {
            out[0] = m->bias;
            tls_record(m);
        }
    }
    out[1] = (W)copy_addr;
    out[2] = copy_addr[0];
    out[3] = copy_addr[1];
    out[4] = (W)&thread;
    out[5] = thread;
    out[6] = tp();
    out[7] = (W)slot;
    for (int i=0; i<SLOT_WORDS; ++i) out[8+i] = slot[i];
    copy_addr[0] = 100;
    out[12] = choose();
    for (int i=0; i<SLOT_WORDS; ++i) out[13+i] = slot[i];
    out[17] = choose();
    return out;
}
"""

START = {
    "X86_64": """
    call run
    mov %rax,%rsi
    mov $160,%edx
    mov $1,%edi
    mov $1,%eax
    syscall
    xor %edi,%edi
    mov $60,%eax
    syscall
""",
    "X86": """
    call run
    mov %eax,%ecx
    mov $80,%edx
    mov $1,%ebx
    mov $4,%eax
    int $0x80
    xor %ebx,%ebx
    mov $1,%eax
    int $0x80
""",
    "Arm": ARM, "ArmBe": ARM, "Aarch64": A64, "Aarch64Be": A64,
    "Ppc64": PPC, "Ppc64Be": PPC, "Sh4": SH, "Sh4Be": SH,
    "Riscv64": RV.replace("a2,80", "a2,160"), "Riscv32": RV,
    "LoongArch64": """
    bl run
    move $a1,$a0
    li.w $a0,1
    li.w $a2,160
    li.w $a7,64
    syscall 0
    li.w $a0,0
    li.w $a7,93
    syscall 0
""",
    "Ppc64V1": """
    .quad .Lstart, .TOC.@tocbase, 0
    .text
.Lstart:
    stdu 1,-128(1)
    bl run
    nop
    mr 4,3
    li 3,1
    li 5,160
    li 0,4
    sc
    li 3,0
    li 0,1
    sc
""",
    "Ppc32": """
    stwu 1,-32(1)
    bl run
    mr 4,3
    li 3,1
    li 5,80
    li 0,4
    sc
    li 3,0
    li 0,1
    sc
""",
    "S390x": """
    aghi %r15,-160
    brasl %r14,run
    lgr %r3,%r2
    lghi %r2,1
    lghi %r4,160
    svc 4
    lghi %r2,0
    svc 1
""",
    "Sparc64": """
    sub %sp,192,%sp
    call run
    nop
    mov %o0,%o1
    mov 1,%o0
    mov 160,%o2
    mov 4,%g1
    ta 0x6d
    mov 0,%o0
    mov 1,%g1
    ta 0x6d
""",
    "M68k": """
    jsr run
    move.l %a0,%d2
    move.l #1,%d1
    move.l #80,%d3
    move.l #4,%d0
    trap #0
    move.l #0,%d1
    move.l #1,%d0
    trap #0
.globl get_tp
get_tp:
    move.l #333,%d0
    trap #0
    move.l %d0,%a0
    rts
.globl thread_address
thread_address:
    bsr get_tp
    lea _GLOBAL_OFFSET_TABLE_@GOTPC(%pc),%a1
    add.l thread@TLSIE(%a1),%a0
    rts
""",
}


def config(name, clang, sysroots, rtld):
    if name in SYSTEM:
        qemu, _, flags = EXTRA[name]
        cc = [clang, *flags.split()]
        interp = rtld / (name + ".so")
        if name == "Riscv32":
            cc = [clang, "--target=riscv32-linux-gnu", "-march=rv32gc", "-mabi=ilp32d"]
    else:
        qemu, triple = TARGETS[name]
        cc = [clang, "--target=" + triple]
        if name == "Arm":
            cc.append("-march=armv7-a")
        if qemu:
            interp, = [p for p in (sysroots / triple).glob("lib*/ld*.so.*") if not p.is_symlink()]
        else:
            interp = Path("/lib64/ld-linux-x86-64.so.2")
    if name in ("Sh4", "Sh4Be"):
        cc = [sysroots / "bin/sh4-linux-gnu-gcc-14"]
        cc.append("-fno-isolate-erroneous-paths-dereference")
        if name == "Sh4Be":
            cc.append("-mb")
    cmd = [sysroots / "bin" / ("qemu-" + qemu)] if qemu else []
    return cc, [*cmd, interp, "--library-path", ".", "./driver"]


def fixture(work, record, linker, clang, sysroots, rtld):
    name, _, width, be, _, _, _, _, _, _, _, irel, _, desc, mod, dt, _ = record.split()
    cc, execute = config(name, clang, sysroots, rtld)
    env = tool_env(sysroots)
    work.mkdir(exist_ok=True)
    ld = [linker, "--hash-style=both", "-z", "noexecstack"]
    if name in ("Sh4", "Sh4Be", "Ppc64V1"):
        ld[1:1] = ["--flavor", "ld.bfd"]
    if name in ("Arm", "ArmBe"):
        # The freestanding observer has no libgcc __aeabi_read_tp helper.
        # Both ARMv7 guests expose the user thread pointer in TPIDRURO.
        cc.append("-mtp=cp15")
    if name == "ArmBe":
        ld.append("--be8")
    count = {"Ppc64V1": 3, "Sparc64": 4}.get(name, 1)
    flags = [f"-DDTPMOD={mod}", f"-DDTPOFF={dt}", f"-DTLSDESC={desc}", f"-DSLOT_WORDS={count}",
             "-ffreestanding", "-fno-stack-protector", "-fno-asynchronous-unwind-tables", "-O2"]
    for src, text, pic in [("provider", PROVIDER, "-fPIC"), ("driver", DRIVER, "-fno-pic")]:
        subprocess.run([*cc, *flags, pic, "-DUSE_IFUNC=" + str(int(irel != "0")),
                        "-c", "-x", "c", "-", "-o", src + ".o"],
                       input=text, cwd=work, env=env, text=True, check=True)
    word = ".quad " if width == "8" else ".long "
    section = '.section .opd,"aw"' if name == "Ppc64V1" else ".text"
    (work / "start.S").write_text(section + "\n.globl _start\n_start:\n" + START[name] +
                                  '\n.section .rodata,"a"\n.globl copy_addr\ncopy_addr:\n' + word + "item\n")
    if name == "M68k":
        subprocess.run([sysroots / "bin/m68k-linux-gnu-as", "start.S", "-o", "start.o"],
                       cwd=work, env=env, check=True)
    else:
        subprocess.run([*cc, "-c", "start.S", "-o", "start.o"], cwd=work, env=env, check=True)
    target = list(map(int, record.split()[1:]))
    # Match the compiler's e_flags, including the RISC-V float ABI.
    offset = 36 if width == "4" else 48
    target[3] = int.from_bytes((work / "provider.o").read_bytes()[offset:offset+4],
                               "big" if int(be) else "little")
    write_object(work / "gd.o", target, True, access_only=True)
    (work / "versions").write_text("PARITY { global: item; choose; thread; hook; implementation; };\n")
    subprocess.run([*ld, "-shared", "-soname", "provider.so", "--version-script", "versions",
                    "-o", "provider.so", "gd.o", "provider.o"], cwd=work, check=True)
    if name == "X86":
        ld.append("--image-base=0x8048000")
    subprocess.run([*ld, "-z", "lazy", "--dynamic-linker=/ld.so", "-o", "driver",
                    "start.o", "driver.o", "provider.so"], cwd=work, check=True)
    modes = {"lazy": {}, "now": {"LD_BIND_NOW": "1"}, "uncached": {"LD_BIND_NOT": "1"}}
    for mode, guest_env in modes.items():
        live = subprocess.check_output(execute, cwd=work, env=guest_env, timeout=15)
        write_report(work, mode, width, be, live)


def run(root, linker, clang, sysroots, rtld):
    probe = root / "abi"
    build_probe(Path(__file__).with_name("dyn_parity_probe.rs"), probe,
                {"bald_elf_arch_dynamic", "bald_elf_types"})
    expected = set(TARGETS) | (SYSTEM if rtld else set())
    rows = subprocess.check_output([probe], text=True).splitlines()
    records = [r for r in rows if r.split()[0] in expected]
    if len(records) != len(expected) or {r.split()[0] for r in records} != expected:
        raise RuntimeError("missing or duplicate mixed startup target")
    (root / "records").write_text("\n".join(records))
    for record in records:
        fixture(root / record.split()[0], record, linker, clang, sysroots, rtld)
    subprocess.run(["lean", "-DwarningAsError=true", "--run",
                    "verification/DynParityLive.lean", root], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    parser.add_argument("--sysroots", required=True, type=Path)
    parser.add_argument("--clang", required=True, type=Path)
    parser.add_argument("--rtld", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        run(Path(directory), args.linker.resolve(), args.clang.absolute(),
            args.sysroots.absolute(), args.rtld.absolute() if args.rtld else None)
