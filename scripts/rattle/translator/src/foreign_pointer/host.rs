//! Build a private accessor and check the entire allocated ELF image.
//! It must load exactly the requested C symbol through the GOT, read the
//! pointer once, and return. No calls, null substitution or string scan.
use crate::{
    graph::TARGET,
    host_archive::{compiler, module, run},
    reports::{digest, digest_bytes},
    script::archive,
};
use anyhow::{Context, Result, bail, ensure};
use object::{
    Architecture, BinaryFormat, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationFlags, RelocationTarget,
    SectionFlags, SectionKind, SymbolKind, elf,
};
use serde_json::{Value, json};
use std::{fs, path::Path, process::Command};

const LOAD: &[u8] = &[0x48, 0x8b, 0x05, 0, 0, 0, 0, 0x48, 0x8b, 0x00, 0xc3];

pub(super) fn inspect(bytes: &[u8], getter: &str, slot: &str) -> Result<Value> {
    let file = object::File::parse(bytes)?;
    ensure!(
        file.format() == BinaryFormat::Elf
            && file.architecture() == Architecture::X86_64
            && file.kind() == ObjectKind::Relocatable
            && file.is_little_endian(),
        "unsupported C pointer object"
    );
    let mut symbols = file.symbols().filter(|s| s.name().ok() == Some(getter));
    let f = symbols.next().context("missing C pointer accessor")?;
    ensure!(
        symbols.next().is_none()
            && f.is_global()
            && !f.is_weak()
            && f.kind() == SymbolKind::Text
            && f.address() == 0
            && f.size() == LOAD.len() as u64,
        "unexpected C pointer accessor"
    );
    let code = f.section_index().context("undefined pointer accessor")?;
    for s in file.sections() {
        if s.index() == code {
            continue;
        }
        let SectionFlags::Elf { sh_flags } = s.flags() else { bail!("non-ELF pointer section") };
        ensure!(
            (s.size() == 0 || sh_flags & u64::from(elf::SHF_ALLOC) == 0)
                && s.relocations().next().is_none()
                && (s.name()? != ".note.GNU-stack" || sh_flags == 0),
            "extra allocated code, data or relocations"
        );
    }
    let text = file.section_by_index(code)?;
    ensure!(
        text.name()? == format!(".text.{getter}")
            && text.kind() == SectionKind::Text
            && matches!(text.flags(),SectionFlags::Elf{sh_flags} if sh_flags==u64::from(elf::SHF_ALLOC|elf::SHF_EXECINSTR))
            && text.data()? == LOAD,
        "C pointer load instructions differ"
    );
    let mut entries = text.relocations();
    let (at, reloc) = entries.next().context("missing C pointer relocation")?;
    let RelocationTarget::Symbol(index) = reloc.target() else { bail!("unnamed C pointer relocation") };
    let target = file.symbol_by_index(index)?;
    ensure!(
        entries.next().is_none()
            && at == 3
            && reloc.addend() == -4
            && !reloc.has_implicit_addend()
            && reloc.size() == 32
            && matches!(reloc.flags(), RelocationFlags::Elf { r_type: elf::R_X86_64_GOTPCREL })
            && target.name()? == slot
            && target.is_global()
            && target.is_undefined()
            && !target.is_weak()
            && matches!(target.flags(), object::SymbolFlags::Elf { st_info: 0x10, st_other: 0 }),
        "different C pointer relocation"
    );
    Ok(json!({"code_sha256":digest_bytes(LOAD),"code_bytes":LOAD.len(),
        "relocation":{"type":"R_X86_64_GOTPCREL","offset":at,"addend":reloc.addend(),"symbol":slot}}))
}

pub(super) fn build(stage: &Path, getter: &str, slot: &str, kind: &str) -> Result<(String, String, Value)> {
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path();
    let (program, version) = compiler(dir)?;
    let source = format!(
        r#"#![no_std]
unsafe extern "C" {{
    static {slot}: *const {kind};
}}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn {getter}() -> *const {kind} {{
    unsafe {{ {slot} }}
}}
"#
    );
    let flags = [
        "--edition=2024",
        "--target",
        TARGET,
        "--crate-name=bald_pointer",
        "--crate-type=lib",
        "--emit=obj",
        "-Copt-level=3",
        "-Cpanic=abort",
        "-Ccodegen-units=1",
        "-Crelocation-model=pic",
        "-Cstrip=debuginfo",
        "-Cforce-unwind-tables=no",
    ];
    fs::write(dir.join("accessor.rs"), &source)?;
    run(Command::new(program).current_dir(dir).args(flags).args(["accessor.rs", "-o", "native.o"]))?;
    let object = fs::read(dir.join("native.o"))?;
    let instructions = inspect(&object, getter, slot)?;
    run(Command::new("llvm-ar").current_dir(dir).args(["rcsD", "native.a", "native.o"]))?;
    let data = fs::read(dir.join("native.a"))?;
    ensure!(module(&data, &[getter])? == object, "different pointer object in archive");
    let mut report = archive::Library::inspect("pointer", &data)?.report();
    ensure!(
        report["definitions"] == json!({(getter):"native.o"}) && report["undefined"] == json!([slot]),
        "unexpected pointer archive symbols"
    );
    report["target"] = json!(TARGET);
    report["rustc"] = json!(version);
    report["rustc_flags"] = json!(flags);
    report["host_sha256"] = json!(digest_bytes(source.as_bytes()));
    report["accessor"] = json!({"name":getter,"result":format!("*const {kind}"),"object":instructions});
    report["boundary"] = json!(
        "Trust the original C declaration, the loader binding and lifetime of the returned pointer. The accessor performs no allocation or validation."
    );
    for file in ["accessor.rs", "native.a", "native.json"] {
        ensure!(!stage.join(file).try_exists()?, "generated pointer file collision");
    }
    fs::write(stage.join("accessor.rs"), source)?;
    fs::write(stage.join("native.a"), &data)?;
    crate::save_json(&stage.join("native.json"), &report)?;
    let id = digest_bytes(&data);
    let rules = archive::rules(&id, &digest(&stage.join("native.json"))?);
    Ok((rules, format!("    cc_deps = [\":native_{id}\"],\n"), report))
}
