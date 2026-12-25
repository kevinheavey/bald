//! Print a finished layout for `verification/image_stage.py`, which checks it against the claim about this stage. Only
//! builds with the `test-hooks` feature of `bald-env` call this.
use anyhow::{Context as _, Result};
use bald_dynamic::SharedObject;
use bald_elf_abi::Phdr;
use bald_input_types::{FileRef, GlobalId};
use bald_layout_types::Layout;
use bald_resolve_types::{Definition, Resolution};
use std::fmt::Write as _;
use std::path::Path;

/// Write a line of fields between tabs for each fact.
pub fn write(
    par: &bald_par::Par,
    path: &Path,
    (files, libraries): (&[FileRef<'_>], &[SharedObject<'_>]),
    resolution: &Resolution<'_>,
    layout: &Layout<'_>,
) -> Result<()> {
    let mut out = String::new();
    let (image, sections) = (&layout.image, &layout.sections);
    let kind = if layout.dynamic.shared {
        "shared"
    } else if image.pie {
        "pie"
    } else {
        "exec"
    };
    writeln!(out, "image\t{kind}\t{}\t{}\t{}", image.page, image.file_data_end, layout.synthetic.tp_addr)?;
    for (index, section) in sections.outsecs.iter().enumerate() {
        let kept = sections.order.iter().any(|id| id.index() == index);
        writeln!(
            out,
            "section\t{index}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            section.name.escape_ascii(),
            section.flags,
            section.sh_type,
            section.align,
            section.size,
            section.addr,
            section.offset.get(),
            u8::from(kept)
        )?;
    }
    for (name, id) in tables(layout) {
        writeln!(out, "table\t{name}\t{id}")?;
    }
    for (index, global) in resolution.globals.iter().enumerate() {
        let value = global.value(resolution.values.get(GlobalId::from_usize_unchecked(index)));
        if let (Definition::LinkerDefined, Some(value)) = (global.def, value) {
            writeln!(out, "name\t{}\t{value}", global.name().escape_ascii())?;
        }
    }
    for copy in layout.dynamic.info.iter().flat_map(|info| &info.metadata.copies).filter(|copy| !copy.duplicate) {
        let global = &resolution.globals[copy.global.index()];
        let Definition::Dynamic { source, size, .. } = global.def else { continue };
        let library = &libraries[source.dso().context("a copy without a library")?.index()];
        let align = library.definition(global.name()).map_or(1, |symbol| library.copy_alignment(symbol));
        writeln!(out, "copy\t{}\t{size}\t{align}\t{}", u8::from(copy.readonly), copy.address)?;
    }
    for (file, placements) in files.iter().zip(&sections.placements) {
        let named = if file.origin.archive_name_len() == 0 { "named" } else { "member" };
        writeln!(out, "file\t{}\t{named}", file.name.escape_debug())?;
        for (index, (section, place)) in file.sections.iter().zip(placements.iter()).enumerate() {
            let Some(output) = place.out_sec.output_section() else { continue };
            let offset = place.offset;
            writeln!(
                out,
                "input\t{index}\t{}\t{}\t{}\t{}\t{}\t{}\t{offset}\t{}",
                file.section_name(section).escape_ascii(),
                { section.sh_flags },
                { section.sh_type },
                { section.sh_addralign },
                { section.sh_size },
                output.index(),
                { section.sh_link }
            )?;
        }
    }
    for header in headers(par, layout)? {
        let Phdr { p_type, p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align, .. } = header;
        writeln!(out, "header\t{p_type}\t{p_flags}\t{p_offset}\t{p_vaddr}\t{p_filesz}\t{p_memsz}\t{p_align}")?;
    }
    std::fs::write(path, out).with_context(|| format!("cannot write {}", path.display()))
}

/// The output sections with contents that Bald makes.
fn tables(layout: &Layout<'_>) -> Vec<(&'static str, usize)> {
    let mut found = Vec::new();
    let mut add = |name, id: Option<bald_layout_merge_types::OutputSectionId>| {
        found.extend(id.map(|id| (name, id.index())));
    };
    let (synthetic, metadata) = (&layout.synthetic, &layout.metadata);
    add("words", synthetic.got_sec);
    add("frames", synthetic.eh_sec);
    add("frameIndex", synthetic.eh_hdr_sec);
    add("interpreter", synthetic.interp_phdr);
    add("resolverWords", synthetic.ifunc_sections.map(|sections| sections.igot));
    add("resolverCode", synthetic.ifunc_sections.map(|sections| sections.iplt));
    add("startupRelocations", synthetic.ifunc_sections.and_then(|sections| sections.rela_iplt));
    add("properties", metadata.gnu_property.as_ref().map(|note| note.section));
    add("identity", metadata.build_id.as_ref().map(|note| note.section));
    if let Some(info) = &layout.dynamic.info {
        let dynamic = &info.layout;
        add("dynamic", Some(dynamic.dynamic_sec));
        add("symbols", Some(dynamic.dynsym_sec));
        add("strings", Some(dynamic.dynstr_sec));
        add("hashes", dynamic.hash_sec);
        add("gnuHashes", dynamic.gnu_hash_sec);
        add("versions", dynamic.gnu_version_sec);
        add("needs", dynamic.gnu_version_r_sec);
        add("defines", dynamic.gnu_version_d_sec);
        add("relocations", dynamic.rela_dyn_sec);
        add("packed", dynamic.relr_dyn_sec);
        add("callRelocations", dynamic.rela_plt_sec);
        add("reserved", dynamic.plt.reserved());
        if let Some(plt) = dynamic.plt.entries() {
            add("callWords", Some(plt.got));
            add("callCode", Some(plt.code));
            add("lazyCode", plt.lazy);
        }
    }
    found
}

/// The program headers as the file gets them.
fn headers(par: &bald_par::Par, layout: &Layout<'_>) -> Result<Vec<Phdr>> {
    let count = usize::try_from(layout.image.phnum)?;
    let start = bald_layout_placement::EHDR_SIZE as usize;
    let mut bytes = vec![0; start + count * size_of::<Phdr>()];
    let view = bald_output_header_layout::of(layout);
    bald_output_program_headers::write_elf_headers(par, &mut bytes, view, 0, 0)?;
    Ok(bytes[start..]
        .as_chunks::<{ size_of::<Phdr>() }>()
        .0
        .iter()
        .map(|row| bytemuck::pod_read_unaligned(row))
        .collect())
}
