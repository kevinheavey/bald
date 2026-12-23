"""Compare compiled RELR and RELA code with the standalone Lean contracts."""
import json
from pathlib import Path
import subprocess
import tempfile

from link_probe import artifacts

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CRATES = ROOT / "crates"

ENCODE = [
    ("lib", "Four => encode_words::<4>", "Four => encode_words::<8>", 4, [4, 0]),
    ("window", "base & 1", "base & 2", 8, [1]),
    ("window", "WORD * 8 - 1", "WORD * 8 - 2", 4, [0, 124]),
    ("window", "bit >= Self::SLOTS", "bit > Self::SLOTS", 8, [0, 512]),
    ("window", "1u64 << bit", "2u64 << bit", 8, [0, 8]),
    ("window", "self.0 |=", "self.0 ^=", 4, [0, 4, 4]),
    ("window", "get() << 1", "get() << 2", 4, [0, 4]),
    ("window", "1) | 1", "1) | 0", 8, [0, 8]),
    ("window", "words * WORD", "words * 4", 8, [0, 8]),
    ("window", "then(|| at + 1)", "then(|| at + 2)", 8, [0, 0, 8]),
    ("window", "next = i + 1", "next = i + 2", 4, [2, 6]),
    ("window", "*index += 1", "*index += 2", 8, [16, 0, 8]),
    ("window", "self.insert(next, index)", "self.insert(address, index)", 8, [0, 8, 16]),
    ("window", "advance::<WORD>(Bitmap::<WORD>::SLOTS)", "advance::<WORD>(1)", 8, [0, 504, 512]),
    ("window", "address.wrapping_sub(cursor.get())", "cursor.get().wrapping_sub(address)", 4, [0, 8]),
]

SETTLE = [
    ("needed > available", "needed >= available", 8, True),
    ("available.max(needed)", "available.min(needed)", 24, True),
    ("if other_sizes_fit", "if !other_sizes_fit", 24, False),
    ("count as u64 * size.bytes()", "count as u64 + size.bytes()", 8, True),
    ("needed > available", "available > needed", 4, True),
]

EMIT = [
    ("offset.checked_add(bytes)? > limit", "offset.checked_add(bytes)? >= limit"),
    ("word(index) } else { 1 }", "word(index) } else { 0 }"),
    ("next += 1", "next += 2"),
    ("let mut next = 0;", "let mut next = 1;"),
    ("count > slots", "count < slots"),
    ("let start = self.offset + index", "let start = 0 + index"),
]


def dependencies():
    names = {
        "bald_elf_types", "bald_address_domains", "bald_elf_replace_elf", "bald_elf_replace_image",
        "bald_elf_replace_spans", "bald_elf_replace_stage", "bald_elf_replace_state", "bald_elf_relr", "bald_par",
        "rayon", "bald_parallel_write",
    }
    packages = ("bald-elf-replace-tables", "bald-address-domains", "bald-parallel-write")
    args = [arg for name in packages for arg in ("-p", name)]
    events = subprocess.check_output(
        ["cargo", "build", "--lib", "--locked", "--message-format=json-render-diagnostics", *args],
        cwd=ROOT, text=True
    )
    outputs = [e for e in map(json.loads, events.splitlines()) if e["reason"] == "compiler-artifact"]
    libs, deps = artifacts(names, consumer="bald_elf_replace_tables", events=outputs)
    flags = ["rustc", "--edition=2024", "-C", "overflow-checks=no", "-A", "unused",
             *(f"-Ldependency={d}" for d in sorted(deps))]
    for name, filename in libs.items():
        flags.extend(["--extern", f"{name}={filename}"])
    return flags


def change(source, before, after):
    if source.count(before) != 1:
        raise ValueError(f"Missing or ambiguous mutation site {before}")
    return source.replace(before, after)


def compile_probe(tmp, flags, name, source):
    src = tmp / "probe.rs"
    exe = tmp / "probe"
    src.write_text(source + "\n" + (HERE / f"relr_{name}_probe.rs").read_text())
    subprocess.run([*flags, src, "-o", exe], check=True)
    return exe


def expected(cases):
    lines = "".join(" ".join(map(str, case)) + "\n" for case in cases)
    return subprocess.check_output(
        ["lean", "-DwarningAsError=true", "--run", HERE / "RelrNative.lean"],
        input=lines, text=True, timeout=60
    ).splitlines()


def check(exe, case, want, *, mutated=False):
    got = subprocess.check_output([exe, *map(str, case[1:])], text=True, timeout=5).strip()
    if (got == want) == mutated:
        raise ValueError(f"{case}, mutated={mutated}, Lean {want}, Rust {got}")


def encoder(tmp, flags):
    src = CRATES / "bald-elf-relr/src"
    original = (src / "lib.rs").read_text()
    window = (src / "window.rs").read_text()
    (tmp / "sites.rs").write_text((src / "sites.rs").read_text())
    (tmp / "window.rs").write_text(window)
    cases = [("encode", 4), ("encode", 4, 8, 2, 6, 2), ("encode", 8, 0, 8, 16, 521),
             ("encode", 8, 2**64 - 2, 2**64 - 10, 2**64 - 10), ("encode", 8, 0, 504, 512)]
    inputs = [("encode", width, *xs) for _, _, _, width, xs in ENCODE]
    answers = dict(zip(cases + inputs, expected(cases + inputs), strict=True))
    base = compile_probe(tmp, flags, "encode", original)
    for case, want in answers.items():
        check(base, case, want)
    for case, (file, before, after, _, _) in zip(inputs, ENCODE, strict=True):
        code = change(original, before, after) if file == "lib" else original
        (tmp / "window.rs").write_text(change(window, before, after) if file == "window" else window)
        check(compile_probe(tmp, flags, "encode", code), case, answers[case], mutated=True)


def settlement(tmp, flags):
    src = (CRATES / "bald-layout-records/src/relr.rs").read_text()
    cases = [("settle", available, int(other)) for _, _, available, other in SETTLE]
    answers = expected(cases)
    base = compile_probe(tmp, flags, "settle", src)
    for case, want in zip(cases, answers, strict=True):
        check(base, case, want)
    for case, want, (before, after, _, _) in zip(cases, answers, SETTLE, strict=True):
        check(compile_probe(tmp, flags, "settle", change(src, before, after)), case, want, mutated=True)


def writer(tmp, flags):
    src = (CRATES / "bald-output-dyn-relocs/src/lib.rs").read_text()
    core = "use bald_address_domains::FileOffset;\n" + src[
        src.index("struct RelrSlots {"):src.index("/// Authentication records are outside")
    ]
    case = ("write",)
    want, = expected([case])
    check(compile_probe(tmp, flags, "emit", core), case, want)
    for before, after in EMIT:
        check(compile_probe(tmp, flags, "emit", change(core, before, after)), case, want, mutated=True)


# Change Rust, compile it with the same dependency graph and require a
# different answer. A compiler error, panic or timeout never counts.
SPARSE = [
    ("$split > $count", "$split >= $count"),
    ("$count - $split > 1", "$count - $split >= 1"),
    ("$tagged ==", "$tagged !="),
    ("DT_RELASZ as u64", "DT_RELA as u64"),
    ("$area.vaddr()", "$area.offset()"),
    ("$holes.len().min", "$holes.len().saturating_sub(1).min"),
    ("$split + n", "$relatives + n"),
    ("$coming[filled..]", "$coming[0..]"),
    ("$relatives..$split", "$split..$split"),
    ("$relatives..$split", "$relatives..$relatives"),
    ("$holes[filled..]", "$holes[0..]"),
    ("hole < $relatives", "hole <= $relatives"),
    ("binary_search(i).is_err()", "binary_search(i).is_ok()"),
    ("binary_search(i)", "binary_search(&0)"),
    ("record.kind == relative", "record.kind != relative"),
    ("filter(goes)", "filter(|i| !goes(i))"),
    ("(split..count)", "(0..count)"),
    ("!gone(record.offset)", "gone(record.offset)"),
    ("splice(0..0, kept)", "splice(0..0, kept.take(0))"),
    ("at * SIZE", "at + SIZE"),
    ("relatives * SIZE", "split * SIZE"),
    ("relatives + others.len()", "split + others.len()"),
    ("area.with_used(size)", "area.with_used(0)"),
    ("?, relatives as u64", "?, split as u64"),
]

READ = [
    ("63 * 8", "62 * 8"),
    ("entry >> 1", "entry >> 2"),
    ("8 * u64::from(slot)", "4 * u64::from(slot)"),
    ("trailing_zeros()", "leading_zeros()"),
    ("word & 1", "word & 2"),
    ("word.checked_add(8)", "word.checked_add(7)"),
    ("bits: 1", "bits: 0"),
    ("cursor.read(first)?.base", "cursor.read(first)?.bits"),
    ("u64::from_le_bytes(bytes)", "u64::from_be_bytes(bytes)"),
    ("address: address_at", "address: size_at"),
    ("size: size_at", "size: address_at"),
    ("DT_RELR as u64", "DT_RELRSZ as u64"),
    ("DT_RELRSZ as u64", "DT_RELR as u64"),
    ("offset, 8))?", "offset, 4))?"),
    ("place, sym: 0", "place, sym: 1"),
    ("i64::from_le_bytes", "i64::from_be_bytes"),
    ("record.sym == 0", "record.sym == 3"),
    ("record.offset & 1", "record.offset & 4"),
    ("(!gone(place))", "(gone(place))"),
    ("file_offset(record.offset)?", "0"),
    ("asked && new.iter()", "!asked && new.iter()"),
]

EDIT = [
    ("record.addend.to_le_bytes()", "record.addend.to_be_bytes()"),
    ("self.other.push(*record)", "self.other.insert(0, *record)"),
    ("self.places.push(record.offset)", "self.places.push(0)"),
    ("tags.address + 8", "tags.address"),
    ("tags.size + 8", "tags.size"),
    ("self.area.used()", "self.area.vaddr()"),
    ("WordSize::Eight", "WordSize::Four"),
    ("word.to_le_bytes()", "word.to_be_bytes()"),
    ("let checkpoint = writes.bytes.len()", "let checkpoint = 0"),
    ("for record in new", "for record in new.iter().rev()"),
    ("plan.finish(area)", "Err::<Ready, _>(String::new())"),
]

# What the crate root gives the in-place writer.
SPARSE_HEADER = """use bald_elf_replace_elf::{Rela, Writes};
use bald_elf_replace_image::Image;
use bald_elf_replace_stage::resolvers_last;
use bald_elf_replace_state::State;
use bald_elf_types::{DT_RELA, DT_RELASZ};
use rayon::prelude::*;
"""

ORDER = [
    ("kind != relative", "kind == relative"),
    ("kind == relative", "kind != relative"),
    ("sort_by_key", "sort_unstable_by_key"),
    ("Self { records, split }", "Self { records, split: 0 }"),
    ("[..self.split]", "[..]"),
]


def tables(tmp, flags):
    src = CRATES / "bald-elf-replace-tables/src"
    replay = (src / "replay.rs").read_text()
    fixture = replay[replay.index("use bald_elf_replace_elf::Segment;"):replay.index("// Each ordered pair")]
    fixture = "\nmod fixture {\nuse super::State;\n" + change(fixture, "fn empty(", "pub fn empty(") + "}\n"
    relr = CRATES / "bald-elf-replace-relr/src"
    lib = (relr / "lib.rs").read_text().split("#[cfg(test)]", 1)[0]
    edit = (relr / "edit.rs").read_text()
    # The in-place writer and its macros, as a module of the probe.
    tables_lib = (src / "lib.rs").read_text()
    start = tables_lib.index("macro_rules! table_extent {")
    body = tables_lib.index("\nfn in_place(", start)
    sparse = tables_lib[start:tables_lib.index("\n}\n", body) + 3]
    sparse = SPARSE_HEADER + change(sparse, "\nfn in_place(", "\npub(crate) fn in_place(")
    for name, variants in [
        ("sparse", [(sparse, "", SPARSE, "in_place.rs")]),
        ("read", [(lib, lib, READ, None), (edit, lib, EDIT, "edit.rs")]),
    ]:
        want = subprocess.check_output(
            ["lean", "-DwarningAsError=true", "--run", HERE / "RelrTableProbe.lean", name], timeout=60
        )
        (tmp / "edit.rs").write_text(edit)
        for original, root, changes, module in variants:
            for pair in [None, *changes]:
                copy = change(original, *pair) if pair else original
                if module:
                    (tmp / module).write_text(copy)
                code = root if module else copy
                exe = compile_probe(tmp, flags, name, code + fixture)
                got = subprocess.check_output([exe], timeout=10)
                if (got == want) != (pair is None):
                    raise ValueError(f"{name} unexpected result for {pair}")


def ordering(tmp, flags):
    src = (CRATES / "bald-elf-replace-tables/src/lib.rs").read_text()
    start = src.index("struct Ordered<'a>")
    methods = "use bald_elf_replace_elf::Rela;\n" + src[start:src.index("#[test]", start)]
    exe = compile_probe(tmp, [*flags, "-O"], "order", methods)
    rows = subprocess.check_output([exe], timeout=10)
    subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "RelrOrderMirExamples.lean"],
                   input=rows, check=True)
    for pair in ORDER:
        exe = compile_probe(tmp, flags, "order", change(methods, *pair))
        if subprocess.check_output([exe], timeout=10) == rows:
            raise ValueError(f"order not sensitive to {pair}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="relr-native-") as directory:
        flags = dependencies()
        for run in (encoder, settlement, writer, ordering, tables):
            run(Path(directory), flags)
    print(f"Rejected {len(ENCODE)} encoder, {len(SETTLE)} settlement and {len(EMIT)} writer mutations")
    print(f"Rejected {len(SPARSE)} sparse, {len(READ)} reader/routing, {len(EDIT)} edit and {len(ORDER)} order mutations")
