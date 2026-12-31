//! Keep the actual target's standard feature detector. The private names,
//! section numbers and constant pool offsets can change with rustc. Walk
//! relocations from both exported symbols and compare the reachable bytes.
use crate::{
    host_archive::{Bridge, run},
    reports::digest_bytes,
};
use anyhow::{Context, Result, bail, ensure};
use object::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget, SectionFlags,
    SectionKind, SymbolKind, elf, read::elf::ElfFile64,
};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    process::Command,
};

const ENTRIES: [&str; 3] = ["bald_cpu_avx2", "bald_cpu_ssse3", "bald_cpu_avx512f"];
const HOST: &str = include_str!("host.rs.in");
const DETECT: &str = include_str!("detect.rs.in");
const DATA: &str = ".rodata.cst16";

fn code(data: &[u8], isolated: bool) -> Result<(BTreeSet<String>, Value)> {
    let object = ElfFile64::<object::LittleEndian>::parse(data)?;
    ensure!(
        object.architecture() == Architecture::X86_64 && object.kind() == ObjectKind::Relocatable,
        "expected x86-64 detector object"
    );
    let mut pending = Vec::new();
    let mut entries = Vec::new();
    for name in ENTRIES {
        let entry = object.symbol_by_name(name).context("missing detector entry")?;
        let index = entry.section_index().context("absent detector section")?;
        let body = object.section_by_index(index)?;
        ensure!(
            entry.is_global()
                && !entry.is_weak()
                && entry.kind() == SymbolKind::Text
                && entry.address() == 0
                && entry.size() == body.size()
                && body.name()? == format!(".text.{name}"),
            "unexpected detector entry {name}"
        );
        entries.push(entry.index());
        pending.push(index);
    }
    let roots = pending.clone();
    let mut sections = BTreeSet::from([".note.GNU-stack".to_owned()]);
    let mut initializer = None;
    let mut functions = BTreeMap::new();
    let mut constants = BTreeSet::new();
    let mut cache = None;
    let mut edges = 0;
    while let Some(i) = pending.pop() {
        let source = object.section_by_index(i)?;
        let name = source.name()?;
        ensure!(
            name.starts_with(".text.")
                && source.kind() == SectionKind::Text
                && source.size() > 0
                && matches!(source.flags(),SectionFlags::Elf{sh_flags} if sh_flags==u64::from(elf::SHF_ALLOC|elf::SHF_EXECINSTR))
                && sections.insert(name.to_string()),
            "unexpected or repeated detector function {name}"
        );
        let mut refs = BTreeMap::new();
        let mut calls = 0;
        let mut cache_refs = 0;
        for (offset, reloc) in source.relocations() {
            let RelocationTarget::Symbol(id) = reloc.target() else { bail!("non-symbol detector relocation") };
            let symbol = object.symbol_by_index(id)?;
            let section = symbol.section_index().context("external detector dependency")?;
            let dest = object.section_by_index(section)?;
            let target = dest.name()?;
            let RelocationFlags::Elf { r_type } = reloc.flags() else { bail!("expected ELF relocation") };
            ensure!(
                !symbol.is_global()
                    && !symbol.is_weak()
                    && reloc.addend() == -4
                    && !reloc.has_implicit_addend()
                    && offset.checked_add(4).is_some_and(|end| end <= source.size()),
                "unsupported detector relocation"
            );
            let mut value = json!({"section":target,"type":r_type,"addend":reloc.addend()});
            match (r_type, dest.kind()) {
                (elf::R_X86_64_PLT32, SectionKind::Text) if symbol.address() == 0 => {
                    calls += 1;
                    // All entries call the same standard initializer.
                    // Visit its body once, rejecting any other shared or cyclic edge.
                    if roots.contains(&i)
                        && let Some(other) = initializer
                    {
                        ensure!(other == section, "detectors use different initializers");
                    } else {
                        if roots.contains(&i) {
                            initializer = Some(section);
                        }
                        pending.push(section);
                    }
                }
                (elf::R_X86_64_PC32, SectionKind::UninitializedData) if symbol.address() == 0 => {
                    cache_refs += 1;
                    ensure!(
                        dest.size() == 8
                            && dest.align() == 8
                            && dest.relocations().next().is_none()
                            && matches!(dest.flags(),SectionFlags::Elf{sh_flags} if sh_flags==u64::from(elf::SHF_ALLOC|elf::SHF_WRITE))
                            && *cache.get_or_insert(section) == section,
                        "unexpected detector cache"
                    );
                    sections.insert(target.to_string());
                }
                (elf::R_X86_64_PC32, _) if target == DATA => {
                    // LLD drops unreachable literals. Compare the two 16-byte
                    // values at their relocated offsets in each object.
                    let addr = symbol.address();
                    ensure!(
                        addr % 16 == 0
                            && dest.align() == 16
                            && dest.relocations().next().is_none()
                            && matches!(dest.flags(),SectionFlags::Elf{sh_flags} if sh_flags==u64::from(elf::SHF_ALLOC|elf::SHF_MERGE))
                            && (!isolated || dest.size() == 32)
                            && constants.insert(addr),
                        "unexpected literal pool"
                    );
                    let bytes = dest.data_range(addr, 16)?.context("missing detector literal")?;
                    value["sha256"] = json!(digest_bytes(bytes));
                    sections.insert(target.to_string());
                }
                _ => bail!("unexpected detector reference {name} to {target}"),
            }
            edges += 1;
            ensure!(refs.insert(offset, value).is_none(), "duplicate detector relocation");
        }
        let expected = if roots.contains(&i) {
            (2, 1, 1)
        } else if Some(i) == initializer {
            (4, 1, 1)
        } else {
            (0, 0, 0)
        };
        ensure!((refs.len(), calls, cache_refs) == expected, "unexpected detector edges at {name}");
        if !refs.is_empty() {
            sections.insert(format!(".rela{name}"));
        }
        functions.insert(name, json!({"sha256":digest_bytes(source.data()?),"align":source.align(),"references":refs}));
    }
    ensure!(
        functions.len() == ENTRIES.len() + 2
            && constants.len() == 2
            && cache.is_some()
            && edges == 2 * ENTRIES.len() + 4,
        "unrecognized standard feature detector"
    );
    if isolated {
        let mut allowed = sections.clone();
        allowed.extend([".strtab".into(), ".symtab".into(), ".shstrtab".into()]);
        for section in object.sections() {
            ensure!(allowed.remove(section.name()?), "unexpected detector section {}", section.name()?);
            if section.name()? == ".note.GNU-stack" {
                ensure!(
                    section.size() == 0 && matches!(section.flags(), SectionFlags::Elf { sh_flags: 0 }),
                    "unexpected stack flags"
                );
            }
        }
        ensure!(allowed.is_empty(), "missing detector sections {allowed:?}");
        for symbol in object.symbols() {
            ensure!(
                !symbol.is_undefined()
                    && !symbol.is_weak()
                    && (!symbol.is_global() || entries.contains(&symbol.index())),
                "unexpected detector symbol"
            );
        }
    }
    Ok((sections, json!(functions)))
}

pub(super) fn publish(root: &Path) -> Result<(String, Value)> {
    Bridge{
        name:super::NAME,
        host_crate:"cpu_host",
        host:HOST,
        bindings:DETECT,
        boundary:"Rust standard AVX2, SSSE3 and AVX-512F detectors. Three unsafe byte-returning imports. Rattle programs still require an x86-64-v3 host.",
    }.publish(root,&ENTRIES,|dir,original|{
        let (sections,expected)=code(original,false)?;
        run(Command::new("llvm-objcopy").current_dir(dir)
            .args(sections.iter().map(|s|format!("--only-section={s}"))).args(["unit.o","only.o"]))?;
        run(Command::new("ld.lld").current_dir(dir).args(["-r","--gc-sections","--strip-debug"])
            .args(ENTRIES.into_iter().flat_map(|name| ["-u", name])).args(["only.o","-o","live.o"]))?;
        run(Command::new("llvm-objcopy").current_dir(dir).args(["--strip-unneeded","--remove-section=.comment","live.o","native.o"]))?;
        let (kept,actual)=code(&fs::read(dir.join("native.o"))?,true)?;
        ensure!(kept==sections && actual==expected,"standard feature detector changed during extraction");
        Ok(expected)
    })
}
