"""Fault and ownership checks for the release output-stage client."""
from pathlib import Path
from signal import SIGBUS
import tempfile
import unittest
from unittest.mock import patch

import cleanup_bindings as binding
import cleanup_calls as audit
import output_cleanup as client


def actions():
    return "".join(f"rt_sigaction({name}, {{sa_handler=0x123, sa_mask=[], "
                   "sa_flags=SA_RESTORER, sa_restorer=0x456}, NULL, 8) = 0\n"
                   for name in ("SIGINT", "SIGTERM", "SIGHUP", "SIGBUS"))


BLOCKED = actions() + "\n".join(audit.MASKS) + "\n"
FAULT = """openat(AT_FDCWD, "unbacked", O_RDWR|O_CREAT|O_EXCL|O_CLOEXEC, 0666) = 3
mmap(NULL, 4096, PROT_READ|PROT_WRITE, MAP_SHARED, 3, 0) = 0x7000
--- SIGBUS {si_signo=SIGBUS, si_code=BUS_ADRERR, si_addr=0x7000} ---
"""
HANDLER = """unlink("current") = 0
unlink("late") = 0
rt_sigaction(SIGBUS, {sa_handler=SIG_DFL, sa_mask=[BUS], sa_flags=SA_RESTORER|SA_RESTART, sa_restorer=0x456}, {sa_handler=0x123, sa_mask=[], sa_flags=SA_RESTORER, sa_restorer=0x456}, 8) = 0
gettid() = 134
getpid() = 134
tgkill(134, 134, SIGBUS) = 0
rt_sigreturn({mask=[USR2]}) = 0
--- SIGBUS {si_signo=SIGBUS, si_code=SI_TKILL, si_pid=134, si_uid=1000} ---
+++ killed by SIGBUS +++
"""


class Cleanup(unittest.TestCase):
    def test_mask_and_error(self):
        audit.inspection(BLOCKED, 134, None, None)
        malformed = BLOCKED.replace("[HUP INT BUS USR2 TERM]", "[HUP INT BUS TERM]")
        with self.assertRaises(ValueError):
            audit.inspection(malformed, 134, None, None)
        failed = (actions() + "rt_sigprocmask(SIG_BLOCK, [HUP INT BUS TERM], 0x123, 8) = "
                  "-1 EIO (Input/output error) (INJECTED)\n")
        audit.inspection(failed, 134, None, None, 1)
        for changed in [failed.replace(" (INJECTED)", ""), failed.replace("EIO", "EINTR"), failed + "unlink(0)\n"]:
            with self.assertRaises(ValueError):
                audit.inspection(changed, 134, None, None, 1)

    def test_release_source_must_only_change_at_declared_sites(self):
        original = client.ROOT.parents[2] / "crates/bald-output-stage/src"
        aliases = ("masked", "restored", "lease")
        with tempfile.TemporaryDirectory() as name:
            folder = Path(name)
            (folder / "lib.rs").write_bytes((original / "lib.rs").read_bytes() + client.EXPORTS)
            errno, calls = {"sites": []}, {"sites": []}
            before, after = b"std::io::Error::last_os_error", b"::rt_errno::Error::last_os_error"
            for file in ("cleanup.rs", "staging.rs"):
                text = (original / file).read_bytes()
                if file == "cleanup.rs":
                    src, dst = b"std::fs::rename", b"::rt_rename::rename"
                    rename = dict(removed_imports=[], sites=[dict(file=file, byte=text.index(src),
                                  before=src.decode(), after=dst.decode(), arguments=["&PathBuf", "&PathBuf"])])
                    text = text.replace(src, dst)
                errno["sites"].append(dict(file=file, byte=text.index(before), before=before.decode(),
                                           after=after.decode()))
                (folder / file).write_bytes(text.replace(before, after, 1))
            calls["input_sha256"] = client.tree_hash(folder)
            for file, callee, ops in [
                ("cleanup.rs", "syscall", [("masked", ["i32", "&u64", "&mut u64", "usize"]),
                                           ("restored", ["i32", "&u64", "*mut u64", "usize"])]),
                ("staging.rs", "fcntl", [("lease", ["i32"]), ("lease", ["i32"])]),
            ]:
                text = (folder / file).read_bytes()
                needle = b"libc::" + callee.encode() + b"("
                a, b, c = text.split(needle)
                for pos, (word, types) in zip((len(a), len(a + needle + b)), ops):
                    calls["sites"].append(dict(file=file, before=callee, byte=pos+6, promoted=types,
                                               symbol=callee, after=word, **{"import": word}))
                for word, _ in ops:
                    text = text.replace(needle, f"libc::{word}(".encode(), 1)
                (folder / file).write_bytes(text)
            calls["output_sha256"] = client.tree_hash(folder)

            def verify():
                client.source_changes(folder, original, calls, aliases, errno, rename)

            verify()
            for record, key, bad in [(calls["sites"][1], "promoted", ["i32"]), (errno["sites"][0], "byte", 0),
                                     (rename["sites"][0], "arguments", ["&Path", "&PathBuf"]),
                                     (rename["sites"][0], "byte", 0), (calls, "input_sha256", "0"*64)]:
                old = record[key]
                record[key] = bad
                with self.subTest(key=key), self.assertRaises(ValueError):
                    verify()
                record[key] = old
            cleanup = folder / "cleanup.rs"
            cleanup.write_bytes(cleanup.read_bytes().replace(b"::rt_rename::rename", b"std::fs::rename"))
            calls["output_sha256"] = client.tree_hash(folder)
            with self.assertRaises(ValueError):
                verify()

    def test_interrupt(self):
        sent = "--- SIGBUS {si_signo=SIGBUS, si_code=SI_USER, si_pid=133, si_uid=1000} ---\n"
        text = BLOCKED + sent + HANDLER
        audit.inspection(text, 134, SIGBUS, b"C")
        early = actions() + sent + HANDLER[HANDLER.index("rt_sigaction"):]
        audit.inspection(early, 134, SIGBUS, b"A")
        for before, after in [
                ('unlink("late")', 'unlink("published")'), ("getpid", "futex(42)\ngetpid"),
                ("SI_TKILL", "SI_USER"), ("handler=SIG_DFL", "handler=0x123"),
                ("tgkill(134, 134", "tgkill(134, 135"), ("tgkill(134, 134", "tgkill(135, 135"),
                ("rt_sigreturn({mask=[USR2]", "rt_sigreturn({mask=[]"), ("killed by SIGBUS", "killed by SIGTERM")]:
            with self.subTest(before=before, after=after), self.assertRaises(ValueError):
                audit.inspection(text.replace(before, after), 134, SIGBUS, b"C")

    def test_mapped_fault(self):
        def check(text, rattle):
            audit.inspection(text, 134, SIGBUS, b"F", fault=audit.mapped_fault(text, rattle))
        text = BLOCKED + FAULT + HANDLER
        check(text, False)
        check(text.replace("O_CLOEXEC", "O_NOCTTY|O_CLOEXEC"), True)
        for before, after in [("MAP_SHARED", "MAP_PRIVATE"), ("3, 0)", "4, 0)"),
                              ("BUS_ADRERR", "SI_USER"), ("si_addr=0x7000", "si_addr=0x7100"),
                              ("O_EXCL", "O_TRUNC"), ("0x7000", "0x7100"), ("0x7000", "0x0")]:
            with self.subTest(before=before), self.assertRaises(ValueError):
                check(text.replace(before, after), False)

    def test_variadic(self):
        def entry(base, tail, n):
            fixed = ["i64"] if base == "syscall" else ["i32", "i32"]
            alias = f"{base}_rattle_va_{n}"
            params = ", ".join(f"v{i}: {ty}" for i, ty in enumerate([*fixed, *tail]))
            decl = f'unsafe extern "C" {{ #[link_name = "{base}"] pub fn {alias}({params}) -> {fixed[0]}; }}'
            return alias, dict(variadic=dict(fixed=len(fixed), promoted=tail, link_name=base,
                                             rust_item=f"pub use self::{base} as {alias};"),
                               item=decl, symbol=dict(ifunc=False, version="GLIBC_2.2.5", weak=base == "fcntl"))
        imports = dict([entry("syscall", ["i32", "&u64", "&mut u64", "usize"], 1),
                        entry("syscall", ["i32", "&u64", "*mut u64", "usize"], 2),
                        entry("fcntl", ["i32"], 8)])
        self.assertEqual(binding.variadic(imports), tuple(imports))
        for i, tail in [(1, ["u32", "&u64", "&mut u64", "usize"]), (2, ["i32", "&u64", "*const u64", "usize"])]:
            with self.assertRaises(ValueError):
                binding.variadic({**imports, **dict([entry("syscall", tail, i)])})

    def test_linked_arguments(self):
        adapters = ("mov rdi,QWORD PTR [r10-0x20] mov rsi,QWORD PTR [r10-0x28] movsxd rsi,esi "
                    "mov rdx,QWORD PTR [r10-0x30] mov rcx,QWORD PTR [r10-0x38] mov r8,QWORD PTR [r10-0x40] "
                    "call 48 <syscall> ret")
        symbols = "".join(" U " + name + "@GLIBC_2.2.5\n" for name in
                          ("raise", "signal", "sigaction", "syscall", "__errno_location", "unlink", "mmap"))
        symbols += " U explicit_bzero@GLIBC_2.25\n"
        stub = "mov eax,0x8 44: jmp r11"
        names = ("block", "restore", "fcntl")
        with patch.object(client.subprocess, "check_output", return_value=symbols):
            with patch.object(client, "disassemble", side_effect=[adapters, adapters, stub]):
                client.adapters(Path("check"), names)
            for args in [[adapters.replace("rsi,esi", "rdi,edi"), adapters, stub],
                         [adapters, adapters.replace("r8,", "r9,"), stub],
                         [adapters, adapters, stub.replace("0x8", "0x9")]]:
                with patch.object(client, "disassemble", side_effect=args), self.assertRaises(ValueError):
                    client.adapters(Path("check"), names)
