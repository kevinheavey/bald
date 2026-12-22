"""Build UEFI programs with the linker script of gnu-efi.

The script makes a shared object that relocates itself, and objcopy turns
that into the PE file that firmware loads. A small loader does what firmware
does with it: map the sections by their headers, then call the entry point
with a system table. Programs from this linker, GNU ld and Bald must print
the same text."""

import argparse
from pathlib import Path
import struct
import subprocess
import tempfile

from link_reference_tools import require, run
from system_link import Bench

PROGRAM = r"""
#include <efi.h>
#include <efilib.h>
typedef struct { const CHAR16 *name; UINTN (*call)(UINTN); } Row;
static UINTN twice(UINTN n) { return 2*n; }
static UINTN square(UINTN n) { return n*n; }
/* These pointers need relocations, and the arrays come from every section
   that the script collects in .data. */
static const Row rows[] = {{L"twice", twice}, {L"square", square}};
Row *volatile chosen = (Row *)&rows[1];
UINTN common[300];
static UINTN zero[40];
extern char ImageBase[], _text[], _etext[], _data[], _edata[], missing[] __attribute__((weak));
static void number(EFI_SYSTEM_TABLE *table, UINTN n) {
    CHAR16 text[24], *p = text+23;
    *p = 0;
    *--p = L'\n';
    do *--p = L'0' + n%10; while (n /= 10);
    table->ConOut->OutputString(table->ConOut, p);
}
EFI_STATUS efi_main(EFI_HANDLE image, EFI_SYSTEM_TABLE *table) {
    for (unsigned i = 0; i < 2; i++) {
        table->ConOut->OutputString(table->ConOut, (CHAR16 *)rows[i].name);
        number(table, StrLen(rows[i].name) + rows[i].call(9));
    }
    number(table, chosen->call(7));
    number(table, common[299] + zero[39] + (missing != 0));
    number(table, _text < _etext && _data < _edata);
    number(table, ((UINTN)ImageBase & 4095) == 0 && ((UINTN)_data & 4095) == 0);
    for (UINTN i = 0; i < 300; i++) common[i] = i;
    number(table, common[299] + (UINTN)image);
    return EFI_SUCCESS;
}
"""

LOADER = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
typedef unsigned short wide;
static __attribute__((ms_abi)) uint64_t output(void *self, wide *s) {
    (void)self;
    while (*s) putchar(*s++);
    return 0;
}
static uint64_t number(const unsigned char *p, int n) { uint64_t v = 0; memcpy(&v, p, n); return v; }
int main(int argc, char **argv) {
    FILE *f = fopen(argv[argc-1], "rb");
    static unsigned char file[1 << 20];
    size_t n = fread(file, 1, sizeof file, f);
    unsigned char *pe = file + number(file+60, 4);
    if (memcmp(file, "MZ", 2) || memcmp(pe, "PE\0\0", 4)) return 2;
    unsigned char *optional = pe+24, *row = optional + number(pe+20, 2);
    size_t size = number(optional+56, 4);
    char *image = mmap(0, size, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    for (int i = 0; i < number(pe+6, 2); i++, row += 40) {
        size_t memory = number(row+8, 4), at = number(row+12, 4), bytes = number(row+16, 4), from = number(row+20, 4);
        if (at+memory > size || from+bytes > n) return 3;
        memcpy(image+at, file+from, bytes < memory ? bytes : memory);
    }
    void *console[] = {0, output};
    void *table[16] = {0};
    table[8] = console;
    return ((__attribute__((ms_abi)) uint64_t (*)(uint64_t, void *))(image + number(optional+16, 4)))(1000, table);
}
"""
# The sections that the makefiles of gnu-efi copy.
KEEP = (".text", ".sdata", ".data", ".rodata", ".dynamic", ".dynsym", ".rel", ".rela", ".rel.*", ".rela.*", ".reloc")
FLAGS = ("-fpic", "-ffreestanding", "-fno-stack-protector", "-fshort-wchar", "-mno-red-zone", "-maccumulate-outgoing-args",
         "-DGNU_EFI_USE_MS_ABI", "-fcf-protection=none")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--root", type=Path, default=Path("/usr"), help="where gnu-efi is installed")
    options = parser.parse_args()
    bench = Bench(options.reference.resolve(), options.bald.resolve())
    lib, include = options.root/"lib", options.root/"include"/"efi"
    script = lib/"elf_x86_64_efi.lds"
    require(script.is_file(), f"{script} is missing, install gnu-efi")
    with tempfile.TemporaryDirectory(prefix="system-link-efi-") as root:
        where = Path(root)
        host = where/"loader"
        run("gcc", "-O1", "-w", "-x", "c", "-", "-o", str(host), source=LOADER)
        seen = {}
        for level in ("-O0", "-O2"):
            obj = where/"program.o"
            run("gcc", *FLAGS, level, f"-I{include}", f"-I{include/'x86_64'}", "-x", "c", "-c", "-", "-o", str(obj), source=PROGRAM)
            for who in ("reference", "gnu", "bald"):
                so, efi = where/f"{who}.so", where/f"{who}.efi"
                run(bench.linkers[who], "-nostdlib", "-znocombreloc", "-shared", "-Bsymbolic", f"-L{lib}", "-T", str(script),
                    "--defsym=EFI_SUBSYSTEM=0xa", str(lib/"crt0-efi-x86_64.o"), str(obj), "-o", str(so), "-lefi", "-lgnuefi")
                run("objcopy", *(x for s in KEEP for x in ("-j", s)), "--target", "efi-app-x86_64", str(so), str(efi))
                p = subprocess.run([host, efi], capture_output=True, text=True, timeout=20)
                seen[who] = (p.returncode, p.stdout)
            expected = "twice23\nsquare87\n49\n0\n1\n1\n1299\n"
            require(all(v == (0, expected) for v in seen.values()), seen)
            data = (where/"reference.so").read_bytes()
            require(struct.unpack_from("<Q", data, 24)[0] != 0, "no entry point")
    print("UEFI programs run with every linker")


if __name__ == "__main__":
    main()
