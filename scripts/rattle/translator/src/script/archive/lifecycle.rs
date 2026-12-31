//! Record startup and shutdown hooks in a single archive member. Never
//! use them or weak definitions as foreign function declarations.
use super::*;
use object::{LittleEndian, RelocationFlags, RelocationTarget, SectionKind, elf, read::elf::SectionHeader};

#[derive(Default, Debug, Clone, serde::Serialize)]
pub(super) struct Hooks {
    member: String,
    // Slot order matters to the system loader. Keep the two arrays separate.
    arrays: BTreeMap<String, Vec<Entry>>,
    pub(super) weak_functions: BTreeSet<String>,
    pub(super) thread_locals: BTreeSet<String>,
}

#[derive(Clone, Debug, serde::Serialize)]
struct Entry {
    offset: u64,
    function: String,
    section: String,
    size: u64,
}

impl Hooks {
    pub(super) fn active(&self) -> bool {
        !self.arrays.is_empty()
    }
    pub(super) fn check(&self, members: usize) -> Result<()> {
        if self.active() {
            ensure!(members == 1, "startup hooks require a single native object");
        } else {
            ensure!(
                self.weak_functions.is_empty() && self.thread_locals.is_empty(),
                "unanchored native weak definition or thread-local object"
            );
        }
        Ok(())
    }
}

pub(super) fn inspect(
    file: &ElfFile64<'_, LittleEndian>,
    member: &str,
    mut inventory: Option<&mut Inventory>,
) -> Result<()> {
    let endian = file.endian();
    for section in file.sections() {
        let name = section.name()?;
        let h = section.elf_section_header();
        let kind = h.sh_type(endian);
        if name == ".debug_info"
            && let Some(i) = &mut inventory
        {
            i.debug.insert(member.to_owned());
        }
        let wanted = match kind {
            elf::SHT_INIT_ARRAY => ".init_array",
            elf::SHT_FINI_ARRAY => ".fini_array",
            elf::SHT_PREINIT_ARRAY => bail!("unsupported native section {name}"),
            _ => {
                ensure!(
                    ![".init", ".fini", ".ctors", ".dtors", ".preinit", ".gnu.lto", ".llvm"]
                        .iter()
                        .any(|p| name.starts_with(p)),
                    "unsupported native section {name}"
                );
                continue;
            }
        };
        let hooks = &mut inventory.as_mut().context("unsupported native section in bridge")?.hooks;
        ensure!(
            name == wanted
                && h.sh_entsize(endian) == 8
                && h.sh_link(endian) == 0
                && h.sh_info(endian) == 0
                && h.sh_flags(endian) == u64::from(elf::SHF_ALLOC | elf::SHF_WRITE)
                && section.address() == 0
                && section.align() == 8
                && section.size() != 0
                && section.size() % 8 == 0
                && section.data()?.iter().all(|b| *b == 0),
            "unsupported native array {name}"
        );
        let mut entries = BTreeMap::new();
        for (offset, reloc) in section.relocations() {
            ensure!(
                offset < section.size()
                    && offset % 8 == 0
                    && reloc.addend() == 0
                    && !reloc.has_implicit_addend()
                    && matches!(reloc.flags(), RelocationFlags::Elf { r_type: elf::R_X86_64_64 }),
                "expected one absolute local function per {name} entry"
            );
            let RelocationTarget::Symbol(id) = reloc.target() else { bail!("unsupported {name} relocation") };
            let target = file.symbol_by_index(id)?;
            ensure!(
                target.is_local()
                    && !target.is_weak()
                    && target.address() == 0
                    && matches!(target.kind(), SymbolKind::Text | SymbolKind::Section),
                "nonlocal or indirect {name} entry"
            );
            let index = target.section_index().context("missing native hook section")?;
            let text = file.section_by_index(index)?;
            let mut symbols =
                file.symbols().filter(|s| s.section_index() == Some(index) && s.kind() == SymbolKind::Text);
            let symbol = symbols.next().context("missing native hook body")?;
            ensure!(
                symbols.next().is_none()
                    && symbol.is_local()
                    && !symbol.is_weak()
                    && symbol.is_definition()
                    && symbol.address() == 0
                    && symbol.size() != 0
                    && symbol.size() == text.size()
                    && identifier(symbol.name()?)
                    && text.name()?.starts_with(".text.")
                    && text.kind() == SectionKind::Text
                    && text.elf_section_header().sh_flags(endian) == u64::from(elf::SHF_ALLOC | elf::SHF_EXECINSTR)
                    && (target.kind() != SymbolKind::Text || id == symbol.index()),
                "ambiguous or incomplete native hook"
            );
            let entry = Entry {
                offset,
                function: symbol.name()?.to_owned(),
                section: text.name()?.to_owned(),
                size: symbol.size(),
            };
            ensure!(entries.insert(offset, entry).is_none(), "duplicate native array slot");
        }
        ensure!(
            entries.len() as u64 == section.size() / 8 && !hooks.arrays.contains_key(name),
            "missing or duplicate native array slots in {name}"
        );
        hooks.member = member.to_owned();
        hooks.arrays.insert(name.into(), entries.into_values().collect());
    }
    Ok(())
}
