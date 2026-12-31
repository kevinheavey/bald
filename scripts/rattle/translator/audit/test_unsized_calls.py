"""Reject missing or misleading evidence for three unsized-argument clients."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest

import borrowed_clients as clients
import native_release


class UnsizedCallChecks(unittest.TestCase):
    def test_initialized_scopes(self):
        call = b"out.assume_init_ref()"
        original = b"x " + call + b"\ny " + call
        generated = original.replace(call, clients.IMPORT + call)
        sites = [dict(file="lib.rs", byte=p+4, method="assume_init_ref", import_byte=p)
                 for p in [original.index(call), original.rindex(call)]]
        edit = dict(rule="initialized slice methods", sites=sites)
        self.assertEqual(clients.initialized(edit, original, generated), original)
        for bad in [original, generated.replace(clients.IMPORT, b"", 1), clients.IMPORT + generated,
                    generated.replace(call, b"out.assume_init_mut()", 1)]:
            with self.assertRaises(ValueError):
                clients.initialized(edit, original, bad)
        edit["sites"][1]["byte"] += 1
        with self.assertRaises(ValueError):
            clients.initialized(edit, original, generated)

    def test_forwarded_slice(self):
        original = b"par.iter_mut(&mut jobs[..count])"
        generated = original.replace(b"iter_mut", b"into_iter")
        route = "/".join(f"DefPathHash(Fingerprint({k}, {k}))" for k in range(4))
        site = {"file": "lib.rs", "byte": 4, "argument": "keep range borrow", "from": "iter_mut",
                "to": "into_iter", "terminal": "rayon::iter::IntoParallelIterator::into_par_iter", "route": route}
        edit = dict(rule="forward mutable slice by reference", edits=[site],
                    comparisons=[dict(records=n, sha256=str(n)*64) for n in [2, 3]])
        self.assertEqual(clients.parallel(edit, original, generated), original)
        for name, value in [("byte", 5), ("route", route + "/extra"), ("terminal", "other::into_par_iter"),
                            ("argument", "reborrow field")]:
            changed = deepcopy(edit)
            changed["edits"][0][name] = value
            with self.assertRaises(ValueError):
                clients.parallel(changed, original, generated)
        for bad in [generated.replace(b"..count", b"..limit"), original, generated + generated]:
            with self.assertRaises(ValueError):
                clients.parallel(edit, original, bad)

    def test_callback_substitution(self):
        original = b"short_branch(dst, off, v, rtype == R_AARCH64_CONDBR19, lld, err)?"
        clone = b"\n # [inline (always)] fn __sc0 (cb : & dyn Fn ()) { cb () } "
        generated = original.replace(b"short_branch", b"__sc0       ") + clone
        copy = dict(source="short_branch", file="lib.rs", input=5, argument="dyn Fn",
                    source_byte=0, generated="__sc0", body_sha256=sha256(clone).hexdigest())
        edit = dict(rule="concrete shared callback calls", calls=1, checked=["library", "test"], copies=[copy])
        self.assertEqual(clients.callback(edit, original, generated), original)
        for bad in [generated.replace(b"cb ()", b"other ()"), generated.replace(b"err)", b"alt)"),
                    generated + clone, original + clone]:
            with self.assertRaises(ValueError):
                clients.callback(edit, original, bad)
        copy["input"] = 4
        with self.assertRaises(ValueError):
            clients.callback(edit, original, generated)

    def test_reference_fails_before_writing_with_ambiguous_inputs(self):
        with tempfile.TemporaryDirectory() as folder:
            for expected, direct, extra in [({}, ["anyhow"], {}), ({"a": 1}, ["anyhow", "anyhow"], {}),
                                             ({"a": 1}, ["anyhow"], {"bytemuck": ["derive"]})]:
                with self.assertRaises(ValueError):
                    native_release.private_reference(Path(folder), "test", b"", expected, direct, features=extra)
            self.assertEqual(list(Path(folder).iterdir()), [])
