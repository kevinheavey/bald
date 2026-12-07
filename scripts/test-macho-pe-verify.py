#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Test macho_verify.py and pe_verify.py.

Outputs the reference LLD links (ld64.lld and lld-link flavors) from small C
programs must pass every rule; copies with one field corrupted must break
the rule that field belongs to. Needs clang and the pinned toolchain's
rust-lld.
"""

import glob
import os
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import macho_verify  # noqa: E402
import pe_verify  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CLANG = os.environ.get("CLANG", "clang")

MACHO_LIB = """
int lib_value = 7;
int lib_func(int x) { return x + lib_value; }
"""
MACHO_MAIN = """
int printf(const char *, ...);
extern int lib_func(int);
static int table_target(int x) { return x * 2; }
int (*table[])(int) = { table_target, lib_func };
const char *names[] = { "a", "b" };
int main(int argc, char **argv) { printf("%s %d\\n", names[argc & 1], table[argc & 1](argc)); return 0; }
"""
LIBSYSTEM = """--- !tapi-tbd
tbd-version: 4
targets: [ arm64-macos, x86_64-macos ]
install-name: '/usr/lib/libSystem.B.dylib'
current-version: 1319
exports:
  - targets: [ arm64-macos, x86_64-macos ]
    symbols: [ _printf, dyld_stub_binder ]
...
"""
PE_LIB = """
__declspec(dllexport) int lib_value = 7;
__declspec(dllexport) int lib_func(int x) { return x + lib_value; }
__declspec(dllexport) int zeta(void) { return 1; }
__declspec(dllexport) int alpha(void) { return 2; }
"""
PE_MAIN = """
__declspec(dllimport) int lib_func(int);
void __stdcall ExitProcess(unsigned);
static int helper(int x) { volatile int a[64]; a[x & 63] = x; return a[(x + 1) & 63] + lib_func(x); }
int (*table[])(int) = { helper, lib_func };
const char *names[] = { "a", "b" };
void mainCRTStartup(void) { ExitProcess(table[1](helper(3)) + names[0][0]); }
"""


def rust_lld():
    sysroot = subprocess.run(["rustc", "--print", "sysroot"], capture_output=True,
                             text=True, cwd=ROOT, check=True).stdout.strip()
    return glob.glob(os.path.join(sysroot, "lib", "rustlib", "*", "bin", "rust-lld"))[0]


def run(*cmd):
    subprocess.run(cmd, check=True, capture_output=True)


def compile_c(directory, name, text, target):
    source, obj = os.path.join(directory, name + ".c"), os.path.join(directory, f"{name}-{target}.o")
    with open(source, "w") as f:
        f.write(text)
    run(CLANG, f"--target={target}", "-O1", "-c", source, "-o", obj)
    return obj


def rules(module, data):
    with tempfile.NamedTemporaryFile(delete=False) as f:
        f.write(data)
    try:
        return {rule for rule, _ in module.check(f.name) or []}
    finally:
        os.unlink(f.name)


class MachOTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.mkdtemp()
        lld = rust_lld()
        sdk = os.path.join(cls.tmp, "sdk", "usr", "lib")
        os.makedirs(sdk)
        with open(os.path.join(sdk, "libSystem.tbd"), "w") as f:
            f.write(LIBSYSTEM)
        cls.outputs = {}
        for arch in ("arm64", "x86_64"):
            lib = compile_c(cls.tmp, "lib", MACHO_LIB, f"{arch}-apple-macos11")
            main = compile_c(cls.tmp, "main", MACHO_MAIN, f"{arch}-apple-macos11")
            for fixups in ("-fixup_chains", "-no_fixup_chains"):
                common = [lld, "-flavor", "darwin", "-arch", arch, "-platform_version", "macos", "13.0", "13.0",
                          "-syslibroot", os.path.join(cls.tmp, "sdk"), "-lSystem", fixups]
                dylib = os.path.join(cls.tmp, f"lib-{arch}{fixups}.dylib")
                exe = os.path.join(cls.tmp, f"main-{arch}{fixups}")
                run(*common, "-dylib", "-install_name", "@rpath/lib.dylib", lib, "-o", dylib)
                run(*common, main, dylib, "-o", exe)
                cls.outputs[arch, fixups, "dylib"] = dylib
                cls.outputs[arch, fixups, "exe"] = exe

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp)

    def data(self, arch, fixups, kind="exe"):
        with open(self.outputs[arch, fixups, kind], "rb") as f:
            return bytearray(f.read())

    def table_offset(self, data):
        macho = macho_verify.MachO(bytes(data))
        checker = macho_verify.Checker(macho)
        checker.symtab()
        address = next(s["value"] for s in checker.symbols if s["name"] == b"_table")
        segment = checker.segment_at(address)
        return segment["fileoff"] + address - segment["vmaddr"]

    def test_reference_outputs_pass(self):
        for key, path in self.outputs.items():
            with self.subTest(key=key):
                self.assertEqual(macho_verify.check(path), [])

    def test_a_changed_code_page_breaks_the_signature(self):
        data = self.data("arm64", "-fixup_chains")
        text = next(s for s in macho_verify.MachO(bytes(data)).sections if s["name"] == "__TEXT,__text")
        data[text["offset"]] ^= 1
        self.assertEqual(rules(macho_verify, data), {"code-signature-hash"})

    def test_rebased_pointers_may_lie_outside_the_image(self):
        # Apple arm64 tags non-unique RTTI names with bit 63; addends reach anywhere.
        for fixups in ("-fixup_chains", "-no_fixup_chains"):
            data = self.data("x86_64", fixups)
            data[self.table_offset(data) + 4] |= 0x0F
            self.assertEqual(rules(macho_verify, data), set())

    def test_a_bind_to_a_missing_dylib(self):
        data = self.data("x86_64", "-no_fixup_chains")
        macho = macho_verify.MachO(bytes(data))
        info = struct.unpack_from("<10I", data, macho.command(macho_verify.LC_DYLD_INFO_ONLY)[0][0] + 8)
        at = next(i for i in range(info[2], info[2] + info[3]) if data[i] & 0xF0 == 0x10)
        data[at] = 0x1F
        self.assertIn("bind-ordinal", rules(macho_verify, data))

    def test_a_chained_bind_to_a_missing_import(self):
        data = self.data("x86_64", "-fixup_chains")
        data[self.table_offset(data) + 8 + 2] = 0x7F
        self.assertIn("chained-bind", rules(macho_verify, data))

    def test_a_symbol_outside_its_section(self):
        data = self.data("x86_64", "-no_fixup_chains")
        macho = macho_verify.MachO(bytes(data))
        symoff = struct.unpack_from("<I", data, macho.command(macho_verify.LC_SYMTAB)[0][0] + 8)[0]
        struct.pack_into("<Q", data, symoff + 8, 0x7777777)
        self.assertIn("symbol-in-section", rules(macho_verify, data))

    def test_a_segment_past_the_end_of_the_file(self):
        data = self.data("x86_64", "-no_fixup_chains")
        macho = macho_verify.MachO(bytes(data))
        at = next(at for cmd, at, _ in macho.commands
                  if cmd == macho_verify.LC_SEGMENT_64 and data[at + 8:at + 18] == b"__LINKEDIT")
        struct.pack_into("<Q", data, at + 48, 0x10000000)
        self.assertIn("segment-in-file", rules(macho_verify, data))

    def test_a_misaligned_section(self):
        data = self.data("x86_64", "-no_fixup_chains")
        struct.pack_into("<I", data, data.index(b"__text\0") + 52, 12)
        self.assertIn("section-addr-align", rules(macho_verify, data))

    def test_an_export_outside_every_section(self):
        data = self.data("x86_64", "-fixup_chains", "dylib")
        macho = macho_verify.MachO(bytes(data))
        trie_at, size = struct.unpack_from("<II", data, macho.command(macho_verify.LC_DYLD_EXPORTS_TRIE)[0][0] + 8)
        trie = bytes(data[trie_at:trie_at + size])
        # The first terminal: its size, a flags byte of 0, then the address ULEB,
        # which becomes the largest value of the same length.
        at = next(i for i in range(1, len(trie)) if trie[i] in (2, 3, 4) and trie[i + 1] == 0)
        end = trie_at + at + 1 + trie[at]
        data[trie_at + at + 2:end] = b"\xff" * (end - trie_at - at - 3) + b"\x7f"
        self.assertIn("export-address", rules(macho_verify, data))

    def test_misnumbered_dysymtab_groups(self):
        data = self.data("x86_64", "-no_fixup_chains")
        macho = macho_verify.MachO(bytes(data))
        at = macho.command(macho_verify.LC_DYSYMTAB)[0][0]
        nlocal = struct.unpack_from("<I", data, at + 12)[0]
        struct.pack_into("<I", data, at + 12, nlocal + 1)
        self.assertIn("dysymtab-groups", rules(macho_verify, data))

    def test_other_formats_are_not_checked(self):
        self.assertIsNone(macho_verify.check(os.path.join(self.tmp, "main.c")))


class PeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.mkdtemp()
        lld = rust_lld()
        cls.outputs = {}
        definition = os.path.join(cls.tmp, "kernel32.def")
        with open(definition, "w") as f:
            f.write("LIBRARY kernel32.dll\nEXPORTS\nExitProcess\n")
        for arch, machine in (("x86_64", "x64"), ("aarch64", "arm64")):
            link = [lld, "-flavor", "link", f"/machine:{machine}", "/nodefaultlib"]
            kernel32 = os.path.join(cls.tmp, f"kernel32-{machine}")
            run(*link, "/dll", "/noentry", f"/def:{definition}", f"/out:{kernel32}.dll")
            lib = compile_c(cls.tmp, "lib", PE_LIB, f"{arch}-pc-windows-msvc")
            main = compile_c(cls.tmp, "main", PE_MAIN, f"{arch}-pc-windows-msvc")
            dll = os.path.join(cls.tmp, f"lib-{machine}")
            run(*link, "/dll", "/noentry", lib, f"/out:{dll}.dll", f"/implib:{dll}.lib")
            exe = os.path.join(cls.tmp, f"main-{machine}.exe")
            run(*link, "/subsystem:console", "/entry:mainCRTStartup", main, f"{dll}.lib",
                f"{kernel32}.lib", f"/out:{exe}")
            cls.outputs[machine, "dll"] = f"{dll}.dll"
            cls.outputs[machine, "exe"] = exe

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp)

    def image(self, machine, kind):
        with open(self.outputs[machine, kind], "rb") as f:
            data = bytearray(f.read())
        image = pe_verify.Image(bytes(data))
        checker = pe_verify.Checker(image)

        def offset(rva):
            section = checker.section_of(rva)
            return section["raw_at"] + rva - section["va"]

        return data, image, offset

    def test_reference_outputs_pass(self):
        for key, path in self.outputs.items():
            with self.subTest(key=key):
                self.assertEqual(pe_verify.check(path), [])

    def test_an_entry_point_in_the_headers(self):
        for machine in ("x64", "arm64"):
            data, image, _ = self.image(machine, "exe")
            struct.pack_into("<I", data, image.optional_at + 16, 0x10)
            self.assertEqual(rules(pe_verify, data), {"entry"})

    def test_a_gap_between_sections(self):
        data, image, _ = self.image("x64", "exe")
        struct.pack_into("<I", data, image.sections_at + 12, image.sections[0]["va"] + 0x1000)
        self.assertIn("section-gap", rules(pe_verify, data))

    def test_a_base_relocation_outside_every_section(self):
        for machine in ("x64", "arm64"):
            data, image, offset = self.image(machine, "exe")
            rva, _ = image.directory(pe_verify.BASERELOC)
            struct.pack_into("<I", data, offset(rva), 0x7FFF000)
            self.assertEqual(rules(pe_verify, data), {"base-reloc-target"})

    def test_relocated_values_may_lie_outside_the_image(self):
        data, image, offset = self.image("x64", "exe")
        rva, _ = image.directory(pe_verify.BASERELOC)
        page = struct.unpack_from("<I", data, offset(rva))[0]
        entry = struct.unpack_from("<H", data, offset(rva) + 8)[0]
        data[offset(page + (entry & 0xFFF)) + 3] ^= 0x40
        self.assertEqual(rules(pe_verify, data), set())

    def test_unwind_data_outside_code(self):
        for machine in ("x64", "arm64"):
            data, image, offset = self.image(machine, "exe")
            rva, _ = image.directory(pe_verify.EXCEPTION)
            struct.pack_into("<I", data, offset(rva), 0x10)
            self.assertIn("pdata-range", rules(pe_verify, data))

    def test_unsorted_export_names(self):
        data, image, offset = self.image("x64", "dll")
        rva, _ = image.directory(pe_verify.EXPORT)
        names = offset(struct.unpack_from("<I", data, offset(rva) + 32)[0])
        first, second = struct.unpack_from("<II", data, names)
        struct.pack_into("<II", data, names, second, first)
        self.assertEqual(rules(pe_verify, data), {"export-sorted"})

    def test_an_iat_outside_the_image(self):
        data, image, offset = self.image("x64", "exe")
        rva, _ = image.directory(pe_verify.IMPORT)
        struct.pack_into("<I", data, offset(rva) + 16, 0x7FFF000)
        self.assertIn("import-iat", rules(pe_verify, data))

    def test_a_wrong_checksum(self):
        data, image, _ = self.image("x64", "dll")
        struct.pack_into("<I", data, image.checksum_at, 0x1234)
        self.assertEqual(rules(pe_verify, data), {"checksum"})

    def test_other_formats_are_not_checked(self):
        self.assertIsNone(pe_verify.check(os.path.join(self.tmp, "main.c")))


class DispatchTests(unittest.TestCase):
    def test_verify_output_checks_each_format(self):
        script = os.path.join(ROOT, "scripts", "verify-output.py")
        with tempfile.TemporaryDirectory() as directory:
            bad = os.path.join(directory, "bad.exe")
            with open(bad, "wb") as f:
                f.write(b"MZ" + bytes(0x3A) + struct.pack("<I", 0x40) + b"PE\0\0" + struct.pack(
                    "<HHIIIHH", 0x8664, 1, 0, 0, 0, 240, 0x22) + struct.pack("<H", 0x20B) + bytes(400))
            result = subprocess.run([sys.executable, script, bad], capture_output=True, text=True)
            self.assertEqual(result.returncode, 1, result.stderr)


if __name__ == "__main__":
    if not shutil.which(CLANG):
        print(f"{CLANG} not found; skipping")
        sys.exit(0)
    unittest.main()
