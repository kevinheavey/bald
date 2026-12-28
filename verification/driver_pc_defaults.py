"""Verify DriverPcDefaultsExtracted against the production ordinary::route closure.

Run with the pinned Aeneas fork and the elf directory of a clean --keep run
containing layout-assign-addresses. This verifier does not change that tree.
Compile the DriverPcDefaults Lean modules against the same tree separately.
"""

import argparse
from pathlib import Path
import re
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
RUNNER = HERE.parent / "scripts/check-crates-aeneas.py"
CRATE = "layout-assign-addresses"
EXTRACTED = HERE / "aeneas/DriverPcDefaultsExtracted.lean"
RECORDS = ["bald_layout_assign_state::_", "bald_layout_script_types::_"]
LEAVES = [
    "std::collections::hash::map::{impl core::default::Default for _}::default",
    "std::collections::hash::map::HashMap",
    "hashbrown::raw::_",
    "hashbrown::map::HashMap",
    "rustc_hash::_",
    "core::option::{impl core::default::Default for _}::default",
    "alloc::vec::{impl core::default::Default for _}::default",
    "alloc::vec::Vec",
    "core::default::_",
]


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def body(text, signature):
    """Only straight-line LLBC. Ignore declarations and storage markers.
    Keep unwind annotations in the patterns, never skip a write or branch."""
    start = signature + "\n{\n"
    require(text.count(start) == 1, signature)
    code, end, _ = text.split(start)[1].partition("\n}")
    require(end, signature)
    return "\n".join(line.strip() for line in code.splitlines()
                     if line.strip() and not line.strip().startswith(("let ", "storage_live(", "storage_dead(")))


def exact(text, signature, instructions):
    actual = body(text, signature)
    require(actual == instructions, f"{signature} changed:\n{actual}")


def leaves(text):
    """Project the actual successful return through RawTable.table and both
    HashMap wrappers. Aeneas cannot lower the raw control pointer with metadata.
    Its address does not enter the items operand. Do not infer a count from
    names, capacity, a Default trait bound, or an assumed empty map."""
    exact(text, "pub fn impl_Default_for_FxBuildHasher::default() -> FxBuildHasher",
          "_0 = FxBuildHasher {  }\nreturn")
    exact(text, "pub fn impl_Default_for_Option::default<T>() -> Option<T>",
          "_0 = Option::None {  }\nreturn")
    exact(text, "pub fn impl_Default_for_u64::default() -> u64", "_0 = const 0u64\nreturn")
    exact(text, "pub fn impl_Default_for_Vec::default<T>() -> Vec<T>", """_3 = transmute<NonNull<u8>>(read ALIGNMENT<T>[{impl core::mem::SizedTypeProperties for T}<T>])
_4 = UsizeNoHighBit { 0: const 0usize }
_5 = Global {  }
_2 = RawVecInner { 0: copy _3, 1: move _4, 2: move _5 }
_6 = PhantomData {  }
_1 = RawVec { 0: move _2, 1: move _6 }
_0 = Vec { buf: move _1, len: const 0usize }
return""")
    exact(text, """pub fn impl_Default_for_HashMap_Global::default<K, V, S>() -> std::collections::hash::map::HashMap<K, V, S, Global>
where
    TraitClause0: (S: Default),""", """hash_builder = TraitClause0::default()
↳⚡ storage_dead(_5)
unwind_continue
_4 = Global {  }
_5 = PhantomData {  }
_3 = RawTable { table: read NEW, alloc: move _4, marker: move _5 }
_2 = hashbrown::map::HashMap { hash_builder: read hash_builder, table: move _3 }
_0 = std::collections::hash::map::HashMap { base: move _2 }
return""")
    require(text.count("const NEW: RawTableInner = NEW()") == 1, "RawTableInner::NEW")
    exact(text, "fn NEW() -> RawTableInner",
          "_0 = hashbrown::raw::{RawTableInner}::new()\n↳⚡ unwind_continue\nreturn")
    raw = body(text, "fn hashbrown::raw::{RawTableInner}::new() -> RawTableInner")
    prefix = """_5 = read hashbrown::control::group::sse2::{Group}::static_empty::{promoted_const}
_4 = &(*_5).1
_3 = as_slice<'_, Tag, 16usize>(copy _4)
↳⚡ undefined_behavior
_6 = &raw const (*_3) with_metadata(read _3.metadata)
_2 = cast<*mut u8>(copy _6)
_1 = transmute<NonNull<u8>>(copy _2)
_0 = RawTableInner { bucket_mask: const 0usize, ctrl: move _1, growth_left: const 0usize, items: const """
    match = re.fullmatch(re.escape(prefix) + r"([0-9]+)usize }\nreturn", raw)
    require(match, f"unexpected raw table constructor:\n{raw}")
    return int(match[1])


def declaration(text, head):
    start = head + "\n"
    require(text.count(start) == 1, head)
    return text.split(start)[1].split("\n\n")[0]


def extract(records, llbc, caller):
    for name in ("ordinary.addresses", "ordinary.route"):
        head = "def " + name
        require(declaration(records, head) == declaration(caller, head), f"caller changed: {name}")
    result = """import LayoutAssignAddresses

/- Checked by verification/driver_pc_defaults.py in both modes.
Use the caller's types and bind the foreign HashMap default explicitly.
All other calls and both result records are the extracted Aeneas code. -/
open Aeneas Aeneas.Std Result bald_layout_assign_addresses
namespace DriverPcDefaults.Extracted
variable {σ : Type} [Foreign σ]

"""
    for name, ty in (("script", "bald_layout_assign_state.PreparedScript"),
                     ("blocks", "bald_layout_script_types.BlockBases")):
        head = "def " + ty + ".Insts.CoreDefaultDefault.default"
        definition = declaration(records, head)
        if name == "script":
            # Abstract precisely this foreign call. The Lean proof supplies the
            # same map projection as both map defaults in ordinary.addresses.
            default = "std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default"
            require(definition.count(default) == 1 and "mapDefault" not in definition, default)
            definition = definition.replace(default, "mapDefault")
            name = """scriptWith
    (mapDefault : (K V : Type) → {S : Type} → core.default.Default S →
      Result (std.collections.hash.map.HashMap K V))"""
        result += f"def {name}\n{definition}\n\n"
    return result + f"""-- LLBC projection of std HashMap.default.base.table.table.items.
def items : Nat := {leaves(llbc)}

end DriverPcDefaults.Extracted
"""


def controls(records, llbc, caller):
    changes = [
        ("items: const 0usize", "items: const 1usize"),
        ("table: read NEW", "table: read OLD"),
        ("_0 = Option::None {  }", "_0 = Option::Some {  }"),
        ("buf: move _1, len: const 0usize", "buf: move _1, len: const 1usize"),
        ("_0 = const 0u64\n    return", "_0 = const 1u64\n    return"),
        ("_0 = FxBuildHasher {  }", "_0 = OTHER {  }"),
    ]
    for before, after in changes:
        require(before in llbc, before)
        try:
            changed = extract(records, llbc.replace(before, after), caller)
        except ValueError:
            continue
        require(changed != EXTRACTED.read_text(), before)
    for before, after in (("eh_frame := (core.default.DefaultU64.default)", "eh_frame := 1#u64"),
                          ("script_writes := v1", "script_writes := v2")):
        require(extract(records.replace(before, after), llbc, caller) != EXTRACTED.read_text(), before)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fork", type=Path)
    parser.add_argument("elf", type=Path)
    args = parser.parse_args()
    runner = runpy.run_path(str(RUNNER))
    tools = runner["tools"](args.fork)
    crate = runner["catalog"]("elf")[0][CRATE]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for checks, mode in ((True, "checked"), (False, "unchecked")):
            driver = runner["Mode"](checks, tools, root, root)
            folder = root / mode / CRATE
            included = crate.get("include", []) + RECORDS
            first = dict(crate, include=included)
            driver.extract(CRATE, first, folder)
            records = driver.generate(CRATE, first, folder).read_text()
            second = dict(crate, include=included + LEAVES)
            driver.extract(CRATE, second, folder / "leaves")
            llbc = subprocess.check_output([tools["charon"], "pretty-print",
                                            folder / "leaves/layout_assign_addresses.llbc"], text=True)
            caller = (args.elf / mode / CRATE / "clean/LayoutAssignAddresses.lean").read_text()
            require(extract(records, llbc, caller) == EXTRACTED.read_text(), f"stale defaults in {mode}")
            controls(records, llbc, caller)
            print(f"{mode}: derived defaults, map projection, caller and 8 rejection controls passed", flush=True)


if __name__ == "__main__":
    main()
