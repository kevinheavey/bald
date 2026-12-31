//! Obtain just the four System entry points from the same standard
//! library as the reference build. An ordinary --emit=obj still depends
//! on a Rust-private realloc fallback. Whole-crate LTO brings it in.
use super::*;
use crate::host_archive::{Bridge, run};
use object::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget, SectionFlags,
    SectionKind, SymbolKind, elf, read::elf::ElfFile64,
};
use std::process::Command;

const HOST: &str = include_str!("host.rs.in");
const LIBRARY: &str = include_str!("allocator.rs.in");
const FUNCTIONS: [(&str, &[&str]); 4] = [
    ("bald_system_allocate", &["malloc", "posix_memalign"]),
    ("bald_system_zeroed", &["calloc", "posix_memalign", "memset"]),
    ("bald_system_free", &["free"]),
    ("bald_system_resize", &["realloc", "posix_memalign", "memcpy", "free"]),
];

// Compare bytes and symbolic relocations before/after extraction. The symbol
// table is renumbered. No numeric index must be relied on across objects.
fn code(data: &[u8], isolated: bool) -> Result<Value> {
    let obj = ElfFile64::<object::LittleEndian>::parse(data)?;
    ensure!(
        obj.architecture() == Architecture::X86_64 && obj.kind() == ObjectKind::Relocatable,
        "expected an x86-64 System relocatable"
    );
    let mut sections = BTreeSet::from([".note.GNU-stack".to_owned(), ".strtab".into(), ".symtab".into()]);
    let mut summary = json!({});
    for (name, imports) in FUNCTIONS {
        let text = format!(".text.{name}");
        sections.insert(text.clone());
        sections.insert(format!(".rela{text}"));
        let sec = obj.section_by_name(&text).context("missing System function section")?;
        let symbol = obj.symbol_by_name(name).context("missing System export")?;
        ensure!(
            sec.kind() == SectionKind::Text
                && !sec.data()?.is_empty()
                && matches!(sec.flags(), SectionFlags::Elf{sh_flags} if sh_flags==u64::from(elf::SHF_ALLOC | elf::SHF_EXECINSTR))
                && symbol.kind() == SymbolKind::Text
                && symbol.is_global()
                && !symbol.is_weak()
                && symbol.address() == 0
                && symbol.size() == sec.size()
                && symbol.section_index() == Some(sec.index()),
            "unexpected body for {name}"
        );
        let mut refs = BTreeMap::new();
        for (offset, r) in sec.relocations() {
            let RelocationTarget::Symbol(index) = r.target() else { bail!("non-symbol System relocation") };
            let target = obj.symbol_by_index(index)?;
            ensure!(
                matches!(r.flags(), RelocationFlags::Elf { r_type: elf::R_X86_64_GOTPCREL })
                    && r.addend() == -4
                    && !r.has_implicit_addend()
                    && offset.checked_add(4).is_some_and(|end| end <= sec.size())
                    && target.is_undefined()
                    && target.is_global()
                    && !target.is_weak()
                    && refs.insert(offset, target.name()?).is_none(),
                "unsupported System relocation at {name}+{offset}"
            );
        }
        let mut expected = imports.to_vec();
        let mut actual = refs.values().copied().collect::<Vec<_>>();
        expected.sort_unstable();
        actual.sort_unstable();
        ensure!(actual == expected, "unexpected imports from {name}: {actual:?}");
        summary[name] = json!({"sha256":digest_bytes(sec.data()?),"align":sec.align(),"gotpcrel":refs});
    }
    if isolated {
        for s in obj.sections() {
            ensure!(sections.remove(s.name()?), "unexpected or duplicate System section {}", s.name()?);
            if s.name()? == ".note.GNU-stack" {
                ensure!(
                    s.size() == 0 && matches!(s.flags(), SectionFlags::Elf { sh_flags: 0 }),
                    "unexpected stack flags"
                );
            }
        }
        ensure!(sections.is_empty(), "missing System sections {sections:?}");
    }
    Ok(summary)
}

pub(super) fn publish(root: &Path) -> Result<(String, Value)> {
    Bridge {
        name: NAME, host_crate:"system_host", host: HOST, bindings:LIBRARY,
        boundary: "Rust GlobalAlloc for System. Layout reconstructed from size and alignment. Four unsafe imports, no automatic axioms.",
    }.publish(root, &FUNCTIONS.map(|(name,_)|name), |dir,original| {
    let expected = code(original, false)?;
    run(Command::new("llvm-objcopy").current_dir(dir).args([
        "--only-section=.text.bald_system_*",
        "--only-section=.rela.text.bald_system_*",
        "--only-section=.note.GNU-stack",
        "unit.o",
        "native.o",
    ]))?;
    let object = fs::read(dir.join("native.o"))?;
    ensure!(code(&object, true)? == expected, "System object changed during extraction");
    Ok(expected)
    })
}
