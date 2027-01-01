"""Bind the BE64 input planner, conversion and partial images to the worker client."""
from collections import Counter
from pathlib import Path
import re

import elf32_source
from section_source import checked, once
import shard_pool_source as pool
from shard_release import REPO, section

CASE = Path(__file__).with_name("be64")
IMAGE = "bd48b479c2a729d3cbd8a4eef46fa2475724013fe17ca0a0f05f14e15a57ac1f"


def packed(source):
    """Only the integer fields of the checked packed Shdr change representation."""
    abi = checked(REPO / "crates/bald-elf-abi/src/lib.rs", elf32_source.FILES["elf-abi"])
    fields = dict(re.findall(r"^    pub (sh_\w+): (u32|u64),$", section(abi, "pub struct Shdr {", "\n}"), re.M))
    reads, writes = Counter(), Counter()

    def project(m):
        name, value = m.groups()
        if value is None:
            reads[name] += 1
            return f".{name}.__bald_load_integer()"
        writes[name, value] += 1
        if fields.get(name) != "u64":
            raise ValueError(("review BE64 field assignment", name, value))
        return f".{name} = bald_elf_abi::__BaldWireU64::__bald_store_integer({value});"

    output = re.sub(r"\.(sh_\w+)(?: = ([^;]+);)?", project, source)
    if (reads != dict(sh_type=6, sh_offset=3, sh_flags=4, sh_size=2, sh_entsize=3, sh_name=2, sh_link=1)
            or writes != Counter([("sh_offset", v) for v in ("len as u64", "offset", "0")] + [("sh_size", "0")])
            or len(fields) != 10 or not set(reads) <= set(fields)):
        raise ValueError(("review BE64 record access", reads, writes))
    return output


def in_place(lib):
    # Only apply_for's slice instantiation, on objects without .opd growth.
    # Check the trait implementation before using its concrete slice call.
    image = checked(REPO / "crates/bald-input-ppc64-opd/src/lib.rs", IMAGE)
    if section(image, "impl Image for [u8] {", "impl Image for bald_input_storage") != """impl Image for [u8] {
    fn prefix(&mut self, len: usize) -> Option<&mut [u8]> {
        self.get_mut(..len)
    }
}
""":
        raise ValueError("changed slice prefix")
    body = section(lib, "pub struct InPlace {", "        bald_input_ppc64_opd::prepare_image(buf,")
    room = section(body, "        let room = if plan.machine", "        Some(InPlace")
    body = once(body, room, "        assert!(plan.machine != EM_PPC64);\n        let room = 0;\n")
    body = once(body, "buf: &mut (impl bald_input_ppc64_opd::Image + ?Sized),", "buf: &mut [u8],")
    body = once(body, "buf.prefix(len)", "buf.get_mut(..len)")
    return body + """        panic!("PPC64 rewriting outside focused client")
    }
}
"""


def project(guest):
    # The input contract rules out the two foreign ownership paths:
    # spliced pages and ppc64 .opd expansion. Keep the complete allocator
    # sizing, bounds checks, deduplication retry and layout of partial images.
    lib = checked(REPO / "crates/bald-input-be64/src/lib.rs", elf32_source.FILES["input-be64"])
    body = section(lib, "use bald_binary_read::endian", "/// Transcode a big-endian 64-bit object")
    body = once(body, "use bald_input_storage::LinkStorage;", "")
    body = once(body, "fn partial<'link, const", "fn partial<const")
    body = once(body, "    storage: &'link LinkStorage,\n", "")
    body = once(body, "Result<&'link [u8]>", "Result<Vec<u8>>")
    if body.count("partial::<true>(par, storage, plan, data, keep)") != 2:
        raise ValueError("review partial image retry")
    body = body.replace("partial::<true>(par, storage, plan, data, keep)", "partial::<true>(par, plan, data, keep)")
    body = once(body, "    let out = storage.with_arena(|arena| arena.alloc(shoff + headers.len() * SHDR));",
                "    let mut image = vec![0u8; shoff + headers.len() * SHDR];\n    let out = &mut image[..];")
    body = once(body, "    Ok(out)\n}", "    Ok(image)\n}")
    if guest:
        body = packed(body)
    transcode = section(lib, "pub fn transcode<'link>", "    let ppc64_object =")
    transcode = once(transcode, "pub fn transcode<'link>", "pub fn transcode")
    transcode = once(transcode, "storage: &'link LinkStorage, ", "")
    transcode = once(transcode, "Result<&'link [u8]>", "Result<Vec<u8>>")
    transcode = once(transcode, "partial::<false>(par, storage,", "partial::<false>(par,")
    minimum = checked(REPO / "crates/bald-input-splice/src/lib.rs", elf32_source.FILES["input-splice"])
    transcode += "    " + section(minimum, "pub const MINIMUM:", "\n").removeprefix("pub ") + "\n"
    transcode += """    assert!(plan.machine != EM_PPC64 || plan.e_type != ET_REL);
    assert!(plan.e_type != ET_REL || data.len() < MINIMUM || plan.phdrs.is_some());
    let mut image = data.to_vec();
    swap_image(par, &mut image, &plan);
    Ok(image)
}
"""
    summary = section(lib, "pub fn summary<'link>", "/// A big-endian 64-bit relocatable object")
    summary = once(summary, "pub fn summary<'link>", "pub fn summary")
    summary = once(summary, "storage: &'link LinkStorage, ", "")
    summary = once(summary, "Result<&'link [u8]>", "Result<Vec<u8>>")
    summary = once(summary, "transcode(par, storage,", "transcode(par,")
    summary = once(summary, "partial::<false>(par, storage,", "partial::<false>(par,")
    selectors = section(lib, "/// What a partial image is for.", "#[cfg(test)]")
    return "\n".join(["mod be64 {", body, transcode, summary, in_place(lib), selectors, "}", """
use be64::InPlace as BigEndianJob;
fn be64_object(par: &Par, data: &[u8], summary: bool) -> Result<Vec<u8>> {
    if summary { be64::summary(par, "member.o", data) }
    else { be64::transcode(par, "member.o", data) }
}
"""])


def add(main, source):
    site = "        18..=20 => elf_image(c, par),"
    main = once(main, site, site + "\n        21..=24 => big_endian(c, par),")
    return "\n".join([main, source, (CASE / "drive.rs").read_text()])


def sources():
    original, control, guest = pool.sources()
    return add(original, (CASE / "cargo.rs").read_text()), add(control, project(False)), add(guest, project(True))
