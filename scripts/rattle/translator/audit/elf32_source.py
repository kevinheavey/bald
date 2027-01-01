"""Bind the copied ELF32 image and relocation consumer to the release closure."""
from pathlib import Path
import re

from section_source import checked, once
from verified import TARGET, completed, package

CASE = Path(__file__).with_name("elf32")
ARTIFACTS = ["bald_elf_abi", "bald_elf_arm_pc", "bald_elf_i386", "bald_elf_sh4",
             "bald_elf_loongarch", "bald_elf_types", "bytemuck"]
FILES = {
    "input-elf32": "a1fdc8dca7954069bd3d55dce068b4ce7737c887d94f760d49c6fc9c21d62000",
    "input-splice": "732a3984e4200cc098ac5b8931af065ea8b34929cafcfc93fca75f34bba0c23a",
    "input-be64": "d29933a0873e673b8cc39635db8bbe81282c057c96c1c4989d343dea949a0e01",
    "elf-byteorder": "85ecdcf44fb95d677fedc0e0d62091f11cc18f8bf3513897034f963020b6f9ec",
    "elf-arm": "b917ca73344bb960da508cadc6e42cfd16f9f0cb2cac6798723639a7847c1c2e",
    "reloc-wire": "de82faa5dbc2c9a95fb2ad890a4faabf948f866d9946f55f13d465b9c534f9dd",
    "elf-abi": "c7a42f5e7dc92c8ad1bf4aacd0664668189d015832a067a041ee8a5442eb1590",
}
ENCODE = "fd581574d9cfc258cc09d75d9e1cda854bebaf7793bb58f81204eee3738ae63f"


def inputs(path, required):
    # A larger reach can be blocked on independent consumers. Require
    # successful individual artifacts, including their Cargo target edges.
    _, read = completed(path, ["reach", "bald", "bald-input-decompress", "bald-input-elf32",
                               "bald-debug-compress", "--release"])
    report, plan, probes = read("report.json"), read("plan.json")["packages"], read("probes.json")
    if (not report["validated"] or report["target"] != TARGET or report["application"] != "bald"
            or report["flags"] != ["--release", "--bin", "bald"] or not report["comparison"]["retained_references"]):
        raise ValueError("wrong application or missing reference comparison")
    pending = list(ARTIFACTS)
    labels = {}
    while pending:
        name = pending.pop()
        if name in labels:
            continue
        key = name.replace("_", "-")
        unit = required[name]
        item = plan[key]
        label = item["label"]
        if (report["expected_units"][name] != unit or probes[key] != {"stage": "passed MIR"}
                or not label or label != report["labels"][key] or item["package_id"] != unit["package_id"]
                or item["features"] != unit["features"] or item["cargo_profile"]["name"] != "release"):
            raise ValueError(("unavailable ELF record dependency", name))
        package(label, name)
        labels[name] = label
        pending.extend(dep.replace("-", "_") for dep in item["dependencies"])
    return {name: labels[name] for name in ARTIFACTS}


def region(source, start, end):
    if source.count(start) != 1:
        raise ValueError(("ambiguous ELF region", start))
    begin = source.index(start)
    return source[begin:source.index(end, begin + len(start))]


def projection(repo, *, translated_pool=False):
    root = repo / "crates"
    files = {name: checked(root / ("bald-" + name) / "src/lib.rs", digest) for name, digest in FILES.items()}
    partial = region(files["input-be64"], "/// What a partial image is for.", "#[cfg(test)]")
    partial = ("mod bald_input_be64 {\nuse bald_elf_types::{SHT_NOBITS, SHT_PROGBITS, SHT_STRTAB, SHT_SYMTAB, "
               "SHT_SYMTAB_SHNDX, SHT_REL, SHT_RELA, SHT_RELR, SHT_HASH, SHT_GNU_HASH};\n" + partial + "\n}")
    elf = files["input-elf32"]
    header = region(elf, "use bald_binary_read::endian", "use bald_input_storage::LinkStorage;")
    body = region(elf, "// Always inlined:", "#[cfg(test)]")
    if body.count("storage: &'link LinkStorage") != 2 or body.count("Result<&'link [u8]>") != 3:
        raise ValueError("review returned ELF lifetimes")
    body = body.replace("storage: &'link LinkStorage", "storage: &ImagePolicy")
    # The two outer functions return owned images. The content closure
    # still borrows its source sections directly.
    body = body.replace(") -> Result<&'link [u8]> {", ") -> Result<Vec<u8>> {")
    if body.count("| -> Result<&'link [u8]>") != 1 or body.count("bald_error::unsupported(") != 3:
        raise ValueError("review input content borrows or error types")
    minimum = region(files["input-splice"], "pub const MINIMUM:", "\n")
    if minimum != "pub const MINIMUM: usize = 256 << 10;":
        raise ValueError("review the copied-image gate")
    # The input contract explicitly excludes any image that can request
    # a shared mapping. Check the original computed placement as well.
    allocation = region(body, "    enum Image<'a> {", "    // New copies")
    body = once(body, allocation, """    assert!(!spliced.contains(&true));
    let mut image = vec![0u8; total];
    let out: &mut [u8] = &mut image;

""")
    release = region(body, "    match image {", "\n}")
    body = once(body, release, "    Ok(image)")
    policy = (CASE / "policy.rs").read_text()
    if translated_pool:
        # Keep actual error categories and use the generated relocation,
        # ARM addend and endian implementations without any local copies.
        imports = ("use anyhow::{Context, Result, anyhow, bail}; use bald_par::Par;\n"
                   "use bald_error_core::{ErrorKind, marker_kind};")
        modules = ""
        wrapper = region(policy, "pub fn widen_object(", "    result.map_err(")
        original = (CASE / "original.rs").read_text()
        result = original[original.index("    result.map("):]
        result = once(result, "result.map(|bytes| bytes.to_vec()).map_err", "result.map_err")
        result = once(result, "image_problem(", "crate::image_problem(")
        policy = policy[:policy.index("enum ImageError")] + wrapper + result
    else:
        imports = "use crate::{bald_binary_read, bald_par::Par};"
        modules = local_modules(files, root)
        body = body.replace("bald_error::unsupported(", "ImageError::Unsupported(")
        body = once(body, "anyhow::ensure!(", "ensure!(")
    return "\n".join([
        "mod widening {", imports + " use crate as bald_input_decompress;",
        "mod bald_input_splice {", minimum, "}",
        partial, modules, header, policy, body, "}",
        "use widening::widen_object;",
    ])


def local_modules(files, root):
    orders = region(files["elf-byteorder"], "pub type Fields =", "#[cfg(test)]")
    if orders.count("use rayon::prelude::*;") != 2:
        raise ValueError("review word and record iteration")
    orders = "mod bald_elf_byteorder { use crate::bald_par;\n" + orders.replace("use rayon::prelude::*;", "") + "\n}"

    arm_encode = checked(root / "bald-elf-arm/src/encode.rs", ENCODE)
    arm = files["elf-arm"]
    decode = region(arm_encode, "use crate::Field;", "/// Store `val`")
    # The four extracted modules keep their original visibility relative
    # to each other. Retain the complete addend decoder for each target.
    arm = "\n".join([
        "mod bald_elf_arm { use crate::bald_binary_read;",
        region(arm, "use bald_binary_read::endian", "/// Store a word"),
        region(arm, "/// The implicit addend", "/// ICF's view"),
        region(arm, "pub const fn sb_field_type", "pub const fn static_base_relative"),
        "mod encode {", once(decode, "use crate::Field;", "use super::Field;"), "} }",
    ])
    reloc = region(files["reloc-wire"], "use bald_binary_read::endian", "/// One big-endian ELF64")
    reloc = "mod bald_reloc_wire { use crate::bald_binary_read; use super::bald_elf_arm;\n" + reloc + "\n}"
    # Use the generated generic Boolean selectors. They dispatch to the
    # concrete inherited ByteOrder methods, including method pointers.
    for op, count in (("get16", 3), ("get32", 3)):
        name = "Order::<BE>::" + op
        if arm.count(name) + reloc.count(name) != count:
            raise ValueError(("unexpected endian reads", op))
        generated = "Order::<BE>::__rt_select_414f09f6d866_" + op
        arm = arm.replace(name, generated)
        reloc = reloc.replace(name, generated)
    return "\n".join([orders, arm, reloc])


def packed(source, repo, *, external_reloc=False):
    """Wrap record constructors in generated ABI types, skipping external ones."""
    abi = checked(repo / "crates/bald-elf-abi/src/lib.rs", FILES["elf-abi"])
    for name, count in (("Rela", 3), ("Sym", 6), ("Shdr", 10), ("Ehdr", 14)):
        if name == "Rela" and external_reloc:
            continue
        declaration = region(abi, "pub struct " + name + " {", "\n}")
        fields = re.findall(r"^    pub (\w+): (.*),$", declaration, re.M)
        if len(fields) != count:
            raise ValueError(("review ABI field count", name))
        if name == "Rela":
            old = "Rela { r_offset: u64::from(r_offset), r_info: (u64::from(sym) << 32) | u64::from(rtype), r_addend: addend }"
            lines = ["r_offset: u64::from(r_offset)", "r_info: (u64::from(sym) << 32) | u64::from(rtype)",
                     "r_addend: addend"]
        else:
            (before,) = re.finditer(r"= " + name + r" \{\n((?:[^\n]+\n)+?) +\};", source)
            old = before.group()[2:-1]
            lines = [s.strip().removesuffix(",") for s in before[1].splitlines()]
        values = []
        for (key, ty), line in zip(fields, lines, strict=True):
            field, _, rhs = line.partition(": ")
            if field != key:
                raise ValueError(("review packed field order", field, key))
            value = rhs or key
            if ty not in ("u8", "[u8; 16]"):
                if ty not in ("u16", "u32", "u64", "i64"):
                    raise ValueError(("unexpected wire type", ty))
                value = f"bald_elf_abi::__BaldWire{ty.upper()}::__bald_store_integer({value})"
            values.append("    " + key + ": " + value + ",")
        source = once(source, old, name + " {\n" + "\n".join(values) + "\n}")
    return source


def add(driver, extension):
    updated = once(driver, '        _ => panic!("unknown operation"),',
                   '        18..=20 => elf_image(c, par),\n        _ => panic!("unknown operation"),')
    updated = once(updated, "if c.op == 17 {", "if matches!(c.op, 17 | 19) {") if "if c.op == 17 {" in updated else updated
    return "\n".join([updated, extension, (CASE / "drive.rs").read_text()])


def extend(original, focused, repo):
    return add(original, (CASE / "original.rs").read_text()), add(focused, projection(repo))
