"""Project the runtime relocation key from production MIR and check its callers."""
import argparse
from copy import deepcopy
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

from dyn_select import tree
from relr_encode_mir import ROOT, check, functions

DEST = Path(__file__).with_name("DynOrderMir.lean")
PINS = {
    "output-reloc-order": "acc040e6a7ea1a6da8d59853",
    "bucket-sort": "2c43a0eefc3ddd6ff839d459",
    "output-dyn-relocs": "dcb374a3696be7ba2f225f15",
    "output-dyn": "9da8304a64e210be5e68a47b",
    "output-record-copy": "ca440f609f282abf73d4f91d",
}
CRATES = {
    "output-reloc-order": "sort|records|partition|chunk_starts|scatter",
    "bucket-sort": "stable_sort_slice_by_key|distribute|scatter",
    "output-dyn-relocs": "write_dynamic_impl|write_pie_relative|put_relocation_runs",
    "output-dyn": "write_dynamic",
    "output-record-copy": "expected_end|check_end",
}
RECORDS = "output-reloc-order.records"
KEY = RECORDS + "::{closure#0}"
COUNT = "output-reloc-order.partition::{closure#1}"
SCATTER = "output-reloc-order.scatter"


def collect(root):
    out = {}
    for crate, pattern in CRATES.items():
        path = root / (crate + ".mir")
        subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", "bald-" + crate,
                        "--", "--emit=mir=" + str(path)], cwd=ROOT, check=True)
        bodies = {}
        for h, g in functions(path.read_text()).items():
            n = h.split("(")[0][3:]
            if h.startswith("fn ") and re.match(f"({pattern})(::|$)", n):
                bodies[crate + "." + n] = g
        pin = hashlib.sha256(repr(bodies).encode()).hexdigest()[:24]
        check(pin == PINS[crate], f"changed ordering graph {crate} {pin}")
        out.update(bodies)
    return out


def project(graphs):
    key = graphs[KEY]
    sym = graphs[KEY + "::{closure#1}"]
    constants = (ROOT / "crates/bald-elf-types/src/lib.rs").read_text()

    def predicate(s, lhs):
        op, name = re.search(r"(Eq|Ne)\(move _\d+, const bald_elf_types::(\w+)\)", s).groups()
        literal = int(re.search(rf"pub const {name}: u\d+ = (\w+);", constants)[1], 0)
        return lhs + (" == " if op == "Eq" else " != ") + str(literal)

    ifunc = tree(sym, 1, {2: predicate(sym[2][1], "shndx"), 3: "false"},
                 {"_3": (predicate(sym[1][0], "ty"), None)})
    auth = re.search(r"const (\d+)_u32", graphs["output-reloc-order.sort"][4][0])[1]
    # The repr(u8) discriminants are implicit, in declaration order.
    source = (ROOT / "crates/bald-output-reloc-order/src/lib.rs").read_text()
    body = re.search(r"#\[repr\(u8\)\]\s*enum Category\s*\{([^}]*)\}", source)[1]
    variants = [v.strip() for v in body.split(",") if v.strip()]
    check(len(variants) == 4 and all(v.isidentifier() for v in variants), "unexpected Category layout")
    leaves = {i: str(variants.index(re.fullmatch(r"_25 = Category::(\w+)", key[i][0])[1]))
              for i in [9, 14, 16, 17]}
    category = tree(key, 7, leaves, {"_26": ("kind == irel", None), "_28": ("kind == auth", None),
                                    "_30": ("lld", None), "_31": ("defined", None),
                                    "_34": ("kind == relative", None)})
    # The key always contains the symbol and offset. The caller decides
    # whether to use them or to partition only by category.
    records = graphs[RECORDS]
    check(key[18][-2] == "_0 = (move _36, copy _12, copy _6)", "changed full relocation key")
    check("partition::<" in records[6][-1] and "is_sorted_by_key" in records[7][-1],
          "changed category-only or full-key path")
    check(graphs[RECORDS + "::{closure#1}"][1][0] == "_0 = copy (_3.0: Category)",
          "changed partition key")
    check(graphs[RECORDS + "::{closure#3}"][1][:3] ==
          ["_3 = copy (_5.1: u64)", "_4 = copy (_5.2: u64)", "_0 = (copy _3, copy _4)"],
          "changed secondary key")
    rest = tree(records, 4, {6: "(0, 0)", 7: "(symbol, offset)"},
                {"_11": ("lld", None), "_12": ("combine", None)})
    small, wide = [re.search(r"Shr\(copy _9, const (\d+)_i32\)", key[i][0])[1] for i in [4, 6]]
    mask = int(re.search(r"BitAnd\(move _20, const (\d+)_u32\)", key[4][2])[1])
    check(mask & (mask + 1) == 0, "expected a low-bit mask")
    pieces = tree(key, 2, {4: f"(info / 2^{small},info % {mask+1})",
                           6: f"(info / 2^{wide},info % 2^32)"}, {"_15": ("width == 4", None)})
    # Even, odd and trailing records must all advance by the same amount.
    increments = [re.search(r"AddWithOverflow\(.*const (\d+)_usize\)", graphs[COUNT][i][0])[1]
                  for i in (8, 10, 14)]
    check(len(set(increments)) == 1, "inconsistent category increments")
    count = increments[0]
    check(graphs[COUNT + "::{closure#0}"][2][2] == "_7 = AddWithOverflow(copy _3, copy _5)",
          "changed category sum")
    step = re.search(r"AddWithOverflow\(.*const (\d+)_usize\)", graphs[SCATTER][10][0])[1]
    return f"""-- Generated by dyn_order.py from bald-output-reloc-order.
import DynOrderInput

namespace Relr.Dynamic.Order.Mir

def parts (width info : Nat) := {pieces}

def ifunc (ty shndx : Nat) := {ifunc}

def authenticated (isAarch64 : Bool) (irel : Nat) := if isAarch64 then {auth} else irel

def category (kind relative irel auth : Nat) (lld defined : Bool) : Nat :=
  {category}

def rest (lld combine : Bool) (symbol offset : Nat) : Nat × Nat :=
  {rest}

def countStep : Nat := {count}

def scatterStep : Nat := {step}

end Relr.Dynamic.Order.Mir
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        graphs = collect(Path(tmp))
    output = project(graphs)
    if args.generate:
        DEST.write_text(output)
        return
    check(DEST.read_text() == output, "stale DynOrderMir")
    edits = [(KEY, i, -1, r"0: bb(\d+), otherwise: bb(\d+)", r"0: bb\2, otherwise: bb\1")
             for i in [2, 7, 8, 10, 13, 15]]
    edits += [(RECORDS, i, -1, r"0: bb(\d+), otherwise: bb(\d+)", r"0: bb\2, otherwise: bb\1")
              for i in (4, 5)]
    edits += [(KEY, 4, 0, "8_i32", "9_i32"), (KEY, 6, 0, "32_i32", "31_i32"),
              (KEY+"::{closure#1}", 2, 1, "Ne", "Eq"),
              ("output-reloc-order.sort", 4, 0, "1044", "1043"),
              (KEY, 14, 0, "Category::Ifunc", "Category::Ordinary"),
              (SCATTER, 10, 0, "1_usize", "2_usize")]
    rejects = [(COUNT, i, 0, "1_usize", "2_usize") for i in (8, 10, 14)]
    rejects.append((COUNT + "::{closure#0}", 2, 2, "AddWithOverflow", "SubWithOverflow"))
    for name, block, index, old, new in edits + rejects:
        changed = deepcopy(graphs)
        bb = changed[name][block]
        bb[index] = re.sub(old, new, bb[index])
        check(bb[index] != graphs[name][block][index], f"stale mutation in {name} bb{block}")
        try:
            result = project(changed)
        except ValueError as err:
            if name.startswith(COUNT) and str(err) in {"inconsistent category increments", "changed category sum"}:
                continue
            raise
        check(result != output, f"undetected change in {name} bb{block}")
    print(f"Checked {len(graphs)} relocation ordering graphs and {len(edits) + len(rejects)} changes")


if __name__ == "__main__":
    main()
