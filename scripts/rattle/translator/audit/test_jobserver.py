"""Fail if the jobserver audit would accept changed owners, descriptors or token bytes."""
from hashlib import sha256
import os
from pathlib import Path
import unittest
from unittest.mock import patch

import jobserver as audit
import jobserver_calls as calls


class Jobserver(unittest.TestCase):
    def test_full_source(self):
        before = b"Arc<Shared> Arc::new_cyclic(|me: &Weak<Shared>| {}) Arc::downgrade(&slots.shared)"
        helper = audit.cyclic.TEMPLATE.read_bytes()
        sites = [dict(before="Arc", after="__BaldCyclicOwner", byte=before.index(word))
                 for word in (b"Arc::downgrade", b"Arc::new", b"Arc<")]
        sites.insert(1, dict(before="Weak", after="__BaldCyclicObserver", byte=before.index(b"Weak")))
        edit = dict(rule="private cyclic ownership", sites=sites, helper_sha256=sha256(helper).hexdigest(),
                    comparisons=[dict(records=5, sha256="1" * 64), dict(records=8, sha256="2" * 64)],
                    payload="Shared", classification="compatibility", requires_review=True, file="lib.rs")
        edits = [edit, dict(rule="application binding re-export"), dict(rule="resolved method forwarding"),
                 dict(rule="packed integer records")]
        after = (before.replace(b"Arc", b"__BaldCyclicOwner").replace(b"Weak", b"__BaldCyclicObserver")
                 + b"\n" + helper + audit.EXPORTS)
        audit.check_edit(edits, before, after)
        for bad in (after.replace(b"Acquire", b"Relaxed"), after.replace(b"&slots", b"&other"),
                    after.replace(b"__BaldCyclicObserver", b"Weak"), after + b"\n"):
            with self.assertRaises(ValueError):
                audit.check_edit(edits, before, bad)
        for record, key, value in [(edit, "comparisons", []), (edit, "requires_review", False),
                                   (edit, "helper_sha256", "c" * 64), (sites[0], "byte", 1)]:
            original, record[key] = record[key], value
            with self.assertRaises(ValueError):
                audit.check_edit(edits, before, after)
            record[key] = original

    def test_c_abi(self):
        declarations = {}
        for k, v in (("fcntl", "GLIBC_2.2.5"), ("fstat", "GLIBC_2.33")):
            declarations[k] = dict(item=audit.CALLS[k], modules=["unix"], symbol=dict(ifunc=False, weak=True, version=v))
        variadic = dict(fixed=2, promoted=[], rust_item='unsafe extern "C" { pub fn fcntl(v0: i32, v1: i32, ...) -> i32; }')
        declarations["fcntl"]["variadic"] = variadic
        layout = dict(size=144, alignment=8, fields=[dict(field="st_dev", offset=0, type="u64"),
                                                    dict(field="st_ino", offset=8, type="u64"),
                                                    dict(field="st_mode", offset=24, type="u32")])
        declarations["type::stat"] = dict(layout=layout)
        audit.signatures(declarations)
        for obj, key, value in [(layout, "size", 128), (layout["fields"][1], "offset", 16),
                                (variadic, "promoted", ["i32"]), (variadic, "fixed", 3),
                                (declarations["fstat"]["symbol"], "version", "GLIBC_2.2.5")]:
            old, obj[key] = obj[key], value
            with self.assertRaises(ValueError):
                audit.signatures(declarations)
            obj[key] = old

    def test_variadic_bound(self):
        code = {
            "libc::unix::fcntl::adapter": "movsxd rdi,edi movsxd rsi,esi call 14 <fcntl> movsxd rax,eax",
            "libc::unix::fstat::adapter": "movsxd rdi,edi mov rsi,QWORD PTR [r10-0x28] call 28 <fstat> movsxd rax,eax",
            "fcntl": "14: mov eax,0x8 19: jmp r11",
        }
        with patch.object(audit.execution, "disassemble", side_effect=lambda binary, name: code[name]):
            audit.execution.adapters(None, audit.CALLS)
            for key, pattern in [("fcntl", "0x8"), ("libc::unix::fcntl::adapter", "movsxd rsi,esi"),
                                 ("libc::unix::fstat::adapter", "movsxd rax,eax")]:
                original = code[key]
                code[key] = original.replace(pattern, "0x9")
                with self.assertRaises(ValueError):
                    audit.execution.adapters(None, audit.CALLS)
                code[key] = original

    def test_private_reopens(self):
        rows = [
            "fstat(7, {st_mode=S_IFREG|0600, st_size=62, ...}) = 0",
            "fcntl(3, F_GETFL) = 0 (flags O_RDONLY)",
            "fstat(3, {st_mode=S_IFIFO|0600, st_size=0, ...}) = 0",
            "fcntl(4, F_GETFL) = 0x1 (flags O_WRONLY)",
            "fstat(4, {st_mode=S_IFIFO|0600, st_size=0, ...}) = 0",
            'openat(AT_FDCWD, "/proc/self/fd/3", O_RDONLY|O_NONBLOCK|O_CLOEXEC) = 7',
            'openat(AT_FDCWD, "/proc/self/fd/4", O_WRONLY|O_NONBLOCK|O_CLOEXEC) = 8',
        ]

        def trace(data, rattle=False, mode="pipe"):
            return calls.trace_calls(data, mode, (3, 4, 5, 6), Path("/tmp/channel"), rattle)

        log = "\n".join(rows)
        rt = log.replace("|O_NONBLOCK", "|O_NOCTTY|O_NONBLOCK")
        self.assertEqual(trace(log), [2, 3])
        self.assertEqual(trace(rt, True), [2, 3])
        with self.assertRaises(ValueError):
            trace(rt)
        for bad in [log.replace("O_CLOEXEC", "O_APPEND"), log.replace("O_NONBLOCK|", ""),
                    log.replace(" = 8", " = 7"), log.replace("/fd/4", "/fd/3"),
                    log.replace("S_IFIFO", "S_IFREG"), log.replace("F_GETFL", "F_SETFL"),
                    log.replace(rows[3], ""), log + "\n" + rows[1]]:
            with self.assertRaises(ValueError):
                trace(bad)
        failed = "\n".join(rows[:2] + ["fstat(3, 0x111) = -1 EIO (Input/output error) (INJECTED)"])
        self.assertEqual(trace(failed, mode="read_stat"), [2])
        with self.assertRaises(ValueError):
            trace(failed.replace(" (INJECTED)", ""), mode="read_stat")
        with self.assertRaises(ValueError):
            trace(failed + "\n" + rows[5], mode="read_stat")

    def test_fifo_identity(self):
        data = ('openat(AT_FDCWD, "/tmp/channel", O_RDONLY|O_CLOEXEC|O_PATH) = 7\n'
                'statx(7, "", AT_STATX_SYNC_AS_STAT|AT_EMPTY_PATH, STATX_ALL, '
                '{stx_mask=STATX_ALL, stx_mode=S_IFIFO|0600, ...}) = 0\n'
                'openat(AT_FDCWD, "/proc/self/fd/7", O_RDONLY|O_NONBLOCK|O_CLOEXEC) = 8\n'
                'openat(AT_FDCWD, "/proc/self/fd/7", O_WRONLY|O_NONBLOCK|O_CLOEXEC) = 9\n')
        args = ("fifo", (3, 4, 5, 6), Path("/tmp/channel"), False)
        calls.trace_calls(data, *args)
        for bad in [data.replace("fd/7", "fd/3"), data.replace("statx(7", "statx(8"),
                    data.replace("S_IFIFO", "S_IFCHR"), data.replace("|O_PATH", "")]:
            with self.assertRaises(ValueError):
                calls.trace_calls(bad, *args)

    def test_token_identity_and_multiplicity(self):
        r, w = os.pipe()
        self.addCleanup(os.close, r)
        self.addCleanup(os.close, w)
        original = b"\0z\xffz"
        os.write(w, original[::-1])
        calls.tokens(r, original)
        for bad in [b"", b"\0z\xff", b"++++", b"\0z\xffzz"]:
            os.write(w, bad)
            with self.assertRaises(ValueError):
                calls.tokens(r, original)
