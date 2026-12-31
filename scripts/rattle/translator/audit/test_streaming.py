"""Adversarial checks for the mixed Rust and Rattle output client."""
import errno
from hashlib import sha256
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import streaming as audit


class Streaming(unittest.TestCase):
    def test_load_group_before_stores_and_final_fence(self):
        loads = [f"vmovups {hex(i * 64)}(%rdx,%rax), %zmm{i}" for i in range(4)]
        stores = [f"vmovntdq %zmm{i}, (%rcx)" for i in range(4)]
        body = loads + stores + [loads[0], stores[0], "sfence"]

        def listing(rows, name="cpu_module_bald_output_bytes::streaming::copy"):
            return f"00ab <{name}>:\n" + "".join(f"    {i:x}:   {op}\n" for i, op in enumerate(rows))

        expected = ["load"] * 4 + ["store"] * 4 + ["load", "store", "fence"]
        self.assertEqual(audit.instructions(listing(body)), expected)
        self.assertEqual(audit.instructions(listing(body, "bald_output_bytes::streaming::copy (.llvm.17)")), expected)
        for text in [
            listing(body[:-1]), listing(body + ["sfence"]), listing(body[1:]),
            listing(body[:2] + [stores[0]] + body[2:4] + body[5:]),
            listing([loads[0], loads[1].replace("%zmm1", "%zmm0")] + body[2:]),
            listing(body).replace("0x40(", "0x41("), listing(body).replace("%rdx", "%rdi", 1),
            listing(body).replace("vmovntdq", "vmovups", 1),
            listing(body[:4] + stores[::-1] + body[8:]), listing(body).replace("%zmm0", "%zmm1", 1),
            listing(body, "different::streaming::copy"), listing(body) + "\n" + listing(body),
            listing(body[:5] + ["vpxor %zmm0, %zmm0, %zmm0"] + body[5:]),
        ]:
            with self.subTest(text=text), self.assertRaises(ValueError):
                audit.instructions(text)

    def test_all_sparse_ranges_and_tail(self):
        chunk = audit.CHUNK
        data = bytearray(6 * chunk + 13)
        data[:chunk] = b"B" * chunk
        data[3 * chunk:4 * chunk] = b"q" * chunk
        data[5 * chunk:5 * chunk + 13] = bytes([29]) * 13
        tail = 5 * chunk + os.sysconf("SC_PAGE_SIZE")
        extents = {(0, os.SEEK_HOLE): chunk, (chunk, os.SEEK_DATA): 3 * chunk,
                   (3 * chunk, os.SEEK_HOLE): 4 * chunk, (4 * chunk, os.SEEK_DATA): 5 * chunk,
                   (5 * chunk, os.SEEK_HOLE): tail, (tail, os.SEEK_DATA): None}

        def seek(fd, pos, command):
            result = extents[(pos, command)]
            if result is None:
                raise OSError(errno.ENXIO, "past final extent")
            return result

        with tempfile.TemporaryDirectory() as folder, patch.object(os, "lseek", side_effect=seek):
            file = Path(folder) / "sparse"
            file.write_bytes(data)
            self.assertEqual(audit.contents(file)["sha256"], sha256(data).hexdigest())
            for key in extents:
                save = extents[key]
                extents[key] = key[0] + 8192
                with self.subTest(key=key), self.assertRaises(ValueError):
                    audit.contents(file)
                extents[key] = save
            for wrong in [b"X" + data[1:], data[:-1], data + b"\0"]:
                file.write_bytes(wrong)
                with self.assertRaisesRegex(ValueError, "incorrect output"):
                    audit.contents(file)

    def test_only_the_locked_host_reexport_may_be_masked(self):
        source = (b'#[cfg(feature = "derive")]\n'
                  b'#[cfg_attr(feature = "nightly_docs", doc(cfg(feature = "derive")))]\n'
                  b'pub use bytemuck_derive::{\n  ByteHash, Zeroable,\n};\nfn kept() {}\n')
        edit = dict(rule="host derive import", file="lib.rs", fixed_width=True, offset=source.index(b"pub"),
                    imports=["bytemuck_derive::ByteHash", "bytemuck_derive::Zeroable"])
        masked = audit.mask_import(source, edit)
        self.assertEqual(len(masked), len(source))
        self.assertEqual(masked.strip(), b"fn kept() {}")
        self.assertEqual([len(l) for l in masked.splitlines()], [len(l) for l in source.splitlines()])
        for wrong in [dict(edit, offset=0), dict(edit, fixed_width=False), dict(edit, imports=[])]:
            with self.assertRaises(ValueError):
                audit.mask_import(source, wrong)
        with self.assertRaises(ValueError):
            audit.mask_import(source.replace(b"cfg(", b"other("), edit)

    def test_rehashed_changes_cannot_be_retained_in_native_dependency(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            original, staged = root / "original", root / "cpu_dep"
            for directory in [original, staged]:
                directory.mkdir()
                (directory / "lib.rs").write_bytes(b"pub fn f() {}")
            cargo = dict(source=str(original / "lib.rs"), original_sha256=audit.tree_hash(original),
                         features=["avx512_simd"], package_id="bytemuck")
            proofs = [dict(test=test, namespaces_sha256="1" * 64, mir_sha256="2" * 64) for test in (False, True)]
            info = dict(package="bytemuck", edition="2018", package_id=cargo["package_id"], edits=[],
                        features=cargo["features"], source_sha256=cargo["original_sha256"],
                        host_sha256=audit.tree_hash(staged), native_only={"checks": proofs})
            entry = dict(host_macros={})
            audit.dependency(staged, info, entry, cargo)
            with self.assertRaisesRegex(ValueError, "dependency checks"):
                audit.dependency(staged, dict(info, native_only={"checks": proofs[:1]}), entry, cargo)
            (staged / "lib.rs").write_bytes(b"pub fn changed() {}")
            info["host_sha256"] = audit.tree_hash(staged)
            with self.assertRaisesRegex(ValueError, "unexpected edit"):
                audit.dependency(staged, info, entry, cargo)
