"""Check negative controls for diagnostic and Linux argument experiments."""
from copy import deepcopy
import json
from pathlib import Path
import struct
import tempfile
import unittest

import argument_access as slots
import diagnostic_edits as edits


BODIES = [dict(records=3, sha256="0"*64), dict(records=4, sha256="1"*64)]
LEVELS = [dict(mir_opt_level=v, comparisons=BODIES) for v in [0, 3]]
EXTRA = b"""
#[doc(hidden)]
pub mod __bald_dispatch {
pub use ::bald_env::__bald_dispatch::{AsMutText, TextView};
pub use ::bald_env::__bald_dispatch::{ForwardClone};
pub use ::bald_env::__bald_dispatch::{ForwardIterator, ForwardDoubleEndedIterator};
pub use ::bald_env::__bald_dispatch::{ForwardWrite};
}
"""


class Clients(unittest.TestCase):
    def test_typed_dependency(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)
            params = ["Any\tp|::record|0|T", "NotGeneric\tp|::find|0|U"]
            unit = dict(package_id="p@1", features=["std"], original_sha256="a"*64)
            record = dict(unit="p", package_id="p@1", features=["std"], source_sha256="a"*64, parameters=params)
            changes = [dict(rule="type identity", witness=p.split("\t")[0], endpoint=p.split("\t")[1])
                       for p in params]
            changes[0]["levels"] = LEVELS
            manifest = path / "identity.json"
            manifest.write_text(json.dumps(record))
            self.assertEqual(edits.check_parameters(path, "p", unit, changes), changes)
            for items in [changes + changes, changes[:1], changes[1:]]:
                with self.assertRaises(ValueError):
                    edits.check_parameters(path, "p", unit, items)
            for mutation in [dict(unit="q"), dict(parameters=params[:1]), dict(features=[]),
                             dict(source_sha256="b"*64), dict(package_id="p@2")]:
                manifest.write_text(json.dumps({**record, **mutation}))
                with self.assertRaises(ValueError):
                    edits.check_parameters(path, "p", unit, changes)

    def test_both_index_types(self):
        before = b"let a=|offset| bytes.get(offset).and_then(f); let b=|index| bytes.get(index).and_then(g);"
        after = before.replace(b"| bytes", b": usize| bytes") + EXTRA.replace(b"bald_env", b"bald_args_diagnostics")
        sites = [dict(binding=name, byte=before.index(name.encode()) + len(name), file="lib.rs", callback="and_then")
                 for name in ("offset", "index")]
        change = dict(sites=sites, levels=LEVELS)
        edits.metadata(before, after, change)
        for bad in [after.replace(b"usize", b"u32"), after.replace(b"then(g)", b"then(f)"),
                    after.replace(b"ForwardWrite", b"ForwardRead")]:
            with self.assertRaises(ValueError):
                edits.metadata(before, bad, change)
        for record in [dict(sites=sites[:1]), dict(levels=LEVELS[:1])]:
            with self.assertRaises(ValueError):
                edits.metadata(before, after, {**change, **record})

    def test_preserve_null_check(self):
        name = "__bald_pointer_" + "4"*32
        before = (b'unsafe extern "C" { static program_invocation_name: *const std::ffi::c_char; }\n'
                  b'let name=unsafe { program_invocation_name }; if name.is_null(){return false;}')
        change = dict(classification="foreign", symbol=slots.SLOT, kind="i8", file="lib.rs", accessor=name,
                      declaration=before.index(slots.SLOT.encode()), byte=before.rindex(slots.SLOT.encode()),
                      verification=dict(mir_opt_level=3, owner="::proc_cmdline_is_argv", destination=2, comparisons=BODIES))
        after = before.replace(b"static program_invocation_name:", f"fn {name}() ->".encode())
        after = after.replace(slots.SLOT.encode(), (name + "()").encode()) + EXTRA
        self.assertEqual(slots.checked_source(before, after, change), name)
        for bad in [after.replace(b"false", b"true"), after.replace(b"const", b"mut"),
                    after.replace(name.encode(), b"moved", 1)]:
            with self.assertRaises(ValueError):
                slots.checked_source(before, bad, change)
        moved = deepcopy(change)
        moved["verification"]["destination"] = 3
        with self.assertRaises(ValueError):
            slots.checked_source(before, after, moved)

    def test_got_binding(self):
        # A valid backwards displacement is signed. The referenced address,
        # relocation kind, target and addend must match simultaneously.
        rel = "0000000000000050 00 R_X86_64_GLOB_DAT 0000 program_invocation_name@GLIBC_2.2.5 + 0"
        code = slots.LOAD[:3] + struct.pack("<i", 80 - (110 + 7)) + slots.LOAD[7:]
        data = bytes(12) + code
        slots.linked_load(data, 100, 2, 110, rel)
        for bad in [rel.replace("0050", "0048"), rel.replace("program_", "other_"), rel + "\n" + rel,
                    rel.replace("GLOB_DAT", "COPY"), rel.replace("+ 0", "+ 8")]:
            with self.assertRaises(ValueError):
                slots.linked_load(data, 100, 2, 110, bad)
        with self.assertRaises(ValueError):
            slots.linked_load(data[:-1], 100, 2, 110, rel)
