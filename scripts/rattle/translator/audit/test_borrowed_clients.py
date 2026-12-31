"""Exercise the boundary between the two new rewrites and their consumers."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest

import application
import debug_strings
import input_selection
from verified import ROOT

BODIES = [{"records": n, "sha256": str(n) * 64} for n in (1, 2)]
FORWARD = {"rule": "resolved method forwarding"}


class BorrowedClients(unittest.TestCase):
    def test_lookup(self):
        before = b"call |s| self.known.get(s).copied()"
        after = before.replace(b"get(s)", b"get(&s)")
        control = dict(code_bytes=31, code_sha256="b"*64, relocations=[[3, 9, 1, -4], [23, 4, 3, -4]])
        site = dict(file="strings.rs", byte=before.index(b"get(") + 4, method="get", query="[u8]", value="u64",
                    receiver="hashbrown::HashMap<&[u8], u64>", before="100", after="349", control=control)
        edits = [dict(rule="borrow concrete lookup key", comparisons=BODIES, classification="experimental",
                      sites=[site]), FORWARD]
        self.assertEqual(debug_strings.check_edit(edits, before, after), control)
        for invalid in [before, after + b" ", after.replace(b"&s", b"&t")]:
            with self.assertRaises(ValueError):
                debug_strings.check_edit(edits, before, invalid)
        for change in [dict(after="100"), dict(query="str"), dict(byte=0), dict(method="find"),
                       dict(before=str(1 << 128)), dict(value="usize")]:
            copy = deepcopy(edits)
            copy[0]["sites"][0].update(change)
            with self.assertRaises(ValueError):
                debug_strings.check_edit(copy, before, after)
        for bad in [[3, 4, 7, -4], [6, 2, 2, -4], [27, 1, 1, -4], [28, 9, 2, -4], [23, 4, 0, -4]]:
            copy = deepcopy(edits)
            copy[0]["sites"][0]["control"]["relocations"][1] = bad
            with self.assertRaises(ValueError):
                debug_strings.check_edit(copy, before, after)

    def test_borrowed_search(self):
        before = (ROOT.parents[2] / "crates/bald-input-selection/src/lib.rs").read_bytes()
        helper = input_selection.HELPER.read_bytes()
        root, sites, offset = input_selection.expected_source(before, helper)
        after = (root + b"\n#[doc(hidden)]\npub mod __bald_dispatch {\n"
                 b"pub use ::bald_args_spelling::__bald_dispatch::{ForwardClone};\n}\n")
        family = dict(size_alignment={"os": [32, 8], "str": [32, 8]}, removed=6, added=12,
                      body_fingerprints={k: {str(j): str(90+j) for j in range(5)} for k in ["str", "os"]})
        levels = [dict(mir_opt_level=i, original=dict(comparisons=BODIES), specialized=dict(comparisons=BODIES),
                       implementations=[deepcopy(family), deepcopy(family)]) for i in (0, 3)]
        edits = [dict(rule="specialize private borrowed enum", classification="experimental",
                      enum="Candidates", function="find_with", parameter=2, sites=sites, comparisons=levels),
                 dict(rule="collect borrowed OS strings", classification="experimental",
                      sites=[dict(file="lib.rs", input="array", byte=offset,
                                  implementation="DefPathHash(Fingerprint(6, 9))")],
                      operation_fingerprints=["23", "78"], helper_sha256=sha256(helper).hexdigest(),
                      comparisons=BODIES), FORWARD]
        input_selection.check_edit(edits, before, after, helper)
        for old, new in [(b"push(piece)", b"push(other)"), (b"or_else", b"map"),
                         (b"__bald_borrow_call_str", b"__bald_borrow_call_os"), (b"find_map", b"find")]:
            self.assertIn(old, after)
            with self.assertRaises(ValueError):
                input_selection.check_edit(edits, before, after.replace(old, new, 1), helper)
        for i in range(2):
            for j in range(2):
                copy = deepcopy(edits)
                copy[0]["comparisons"][i]["implementations"][j]["body_fingerprints"]["os"].pop("4")
                with self.assertRaises(ValueError):
                    input_selection.check_edit(copy, before, after, helper)
                copy = deepcopy(edits)
                copy[0]["comparisons"][i]["implementations"][j]["size_alignment"]["str"][0] = 24
                with self.assertRaises(ValueError):
                    input_selection.check_edit(copy, before, after, helper)
        for index in [0, 1]:
            copy = deepcopy(edits)
            copy[index]["comparisons"].pop()
            with self.assertRaises(ValueError):
                input_selection.check_edit(copy, before, after, helper)

    def test_build_dependency_list(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)
            file = path / "BUILD.bazel"
            row = '    deps = ["//library/std","//p","//q"],\n'
            file.write_text(row)
            application.check_deps(path, ["//q", "//p"])
            for text in [row + row, row.replace("//p", "//q"), row.replace('"//q"', '"//q","//r"'),
                         row.replace("deps =", "test_deps =")]:
                file.write_text(text)
                with self.assertRaises(ValueError):
                    application.check_deps(path, ["//p", "//q"])
