"""Check the projection of resolution.rs:317-345 against fresh rustc MIR.

Run with python3 verification/aeneas/DriverEarlyClassifyMir.py. As in
bind_orphans.py the pinned MIR lowering is trusted. We project the right
closure at entry, following normal returns of the storage and naming
accessors. Iterator::any on slices is List.any. The inner classify_all
call is proved separately on the Charon translation.
"""
import hashlib
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from proof_mir import check, emit_mir


def body(text, head):
    check(text.count("\n" + head) == 1, head)
    return text.split("\n" + head)[1].split("\n}", 1)[0]


def blocks(text):
    return {int(n): " ".join(s.split()) for n, s in
            re.findall(r"    bb(\d+): \{\n(.*?)\n    \}", text, re.S)}


def bit(types, name):
    b = blocks(body(types, f"const {name}: u64 = {{"))
    match = re.fullmatch(r"_0 = Shl\(const 1_u64, const (\d+)_i32\); return;", b[1])
    check(match and int(match[1]) < 64, name)
    i = match[1]
    check(b[0] == f'_1 = const {i}_i32 as u32 (IntToInt); _2 = Lt(move _1, const 64_u32); '
          f'assert(move _2, "attempt to shift left by `{{}}`, which would overflow", const {i}_i32) '
          '-> [success: bb1, unwind continue];', name)
    return 1 << int(i)


def lower(mir, types):
    root = "fn run::{closure#10}"
    arm = body(mir, root + "(")
    b = blocks(arm)
    for name, index in (("pre_layout__enabled", 0), ("late_constraints", 6),
                        ("pre_layout__icf", 3), ("files", 8)):
        check(f"debug {name} => (*(_1.{index}:" in arm, name)

    def reviewed(table, ids, digest, *ops):
        region = "\n".join(table[i] for i in ids)
        for op in ops:
            check(op in region, op)
        check(hashlib.sha256(region.encode()).hexdigest() == digest, f"review {ids}")

    # Guard, normal argument preparation and the two Continue/None edges.
    reviewed(b, [0, 1, 2, 49], "17c021d5302330da059d0c0020bdfb6bcf067e204b515c36378e952373a54c8f",
             "[0: bb2, otherwise: bb1]", "[0: bb3, otherwise: bb2]", "Ok(move _5)")
    reviewed(b, range(3, 10), "182eb37e832e47080f1f0906b1d3d4620727f507884d3fe970e22febd1c1cb5c",
             "_78 = no_retag copy (_1.8:", "return: bb10")
    reviewed(b, [15, 16, 17, 18, 20], "5229a7fa8fca83d8b778c632dea5707941a580f36be2b3f637da64e5c0c8b689",
             "branch(move _9)", "0: bb18", "0: bb20", "Ok(move _6)")
    reviewed(b, range(10, 15), "ebcb0411b793287b81091c39e82f1671084a198e5730ffb642e2d0aff7aa2ea2",
             "_89 = no_retag copy (_1.3:", "[0: bb12, otherwise: bb11]", "_27 = const false",
             "_90 = no_retag copy (_1.8:", "iter(copy _90)", "_27 = <std::slice::Iter",
             "Iterator>::any", "classify_all(copy _2, copy _10, copy _78", "move _16, move _27)")
    file = root + "::{closure#0}"
    reviewed(blocks(body(mir, file + "(")), range(3),
             "b905772107a7392b5c4cd9b800b6b5e8bcb6437426425668d60db9c22254f062",
             "((*_5).13: &[bald_elf_abi::Shdr])", "iter(copy _6)", "Iterator>::any")
    header = blocks(body(mir, file + "::{closure#0}("))
    reviewed(header, [0], "3fd71625ed85b1f279a5aac0b2ff770306e67fc3f9b94700c3f33ea055e89604",
             "((*_2).2: u64)", "BitAnd(move _4, move _5)", "Eq(move _3, move _6)")
    mask = bit(types, "SHF_MERGE") | bit(types, "SHF_ALLOC")
    return f"""def force (icf : Bool) (us : List Input) : Bool :=
  icf && us.any fun file => file.sections.any fun flags => flags &&& {mask} == {mask}

def preLayout (PreClass : Type) (enabled late icf : Bool) (us : List Input)
    (call : Bool → Option (Option PreClass)) : Option (Option PreClass) :=
  if !enabled || late then some none else call (force icf us)"""


def verify(mir, types):
    projection = (HERE / "DriverEarlyClassify.lean").read_text()
    check(projection.split("\ndef force ", 1)[1].split("\ntheorem force_iff", 1)[0].strip()
          == lower(mir, types).removeprefix("def force "), "resolution pre-layout projection")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        def read(package):
            path = Path(tmp) / package
            emit_mir(package, path)
            return path.read_text()

        source = read("bald-elf-finish-resolution")
        constants = read("bald-elf-types")
        verify(source, constants)
        for before, after in (("move _16, move _27)", "move _16, const false)"),
                              ("[0: bb12, otherwise: bb11]", "[0: bb11, otherwise: bb12]"),
                              ("BitOr(const bald_elf_types::SHF_MERGE", "BitOr(const 0_u64")):
            try:
                verify(source.replace(before, after), constants)
            except ValueError:
                continue
            raise ValueError(f"accepted change to {before}")
        print("pre-layout MIR matches, three caller mutations rejected")
