//! Build a small native library from selected standard library functions.
//! Every caller validates the actual extracted code and relocations.
use crate::{graph::TARGET, reports::digest_bytes, script::archive};
use anyhow::{Context, Result, ensure};
use object::read::archive::ArchiveFile;
use object::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionFlags, SectionKind, SymbolKind, elf,
    read::elf::ElfFile64,
};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::Command,
};

pub struct Bridge<'a> {
    pub name: &'static str,
    pub host_crate: &'static str,
    pub host: &'a str,
    pub bindings: &'a str,
    pub boundary: &'static str,
}

// Never run the rustup proxy in temporary folders. It may silently
// switch from the repository override to the user's default toolchain.
fn query(cmd: &mut Command) -> Result<String> {
    let output = cmd.output()?;
    ensure!(output.status.success(), "rustc toolchain query failed: {}", String::from_utf8_lossy(&output.stderr));
    Ok(String::from_utf8(output.stdout)?.trim().to_owned())
}

pub(crate) fn compiler(dir: &Path) -> Result<(PathBuf, String)> {
    let wanted = query(Command::new("rustc").arg("-Vv"))?;
    let root = PathBuf::from(query(Command::new("rustc").args(["--print", "sysroot"]))?);
    let program = root.join("bin/rustc");
    ensure!(
        program.is_absolute() && query(Command::new(&program).current_dir(dir).arg("-Vv"))? == wanted,
        "native compiler differs from the selected Rust toolchain"
    );
    Ok((program, wanted))
}

pub fn run(command: &mut Command) -> Result<()> {
    let out = command.output().with_context(|| format!("running {:?}", command.get_program()))?;
    ensure!(out.status.success(), "{:?} failed: {}", command.get_program(), String::from_utf8_lossy(&out.stderr));
    Ok(())
}

pub(crate) fn module<'a>(data: &'a [u8], exports: &[&str]) -> Result<&'a [u8]> {
    ensure!(!exports.is_empty(), "missing native export names");
    let archive = ArchiveFile::parse(data)?;
    ensure!(!archive.is_thin(), "expected self-contained native static library");
    let mut found = BTreeSet::new();
    let mut offset = None;
    for entry in archive.symbols()?.context("unindexed native static library")? {
        let symbol = entry?;
        let Some(&name) = exports.iter().find(|n| n.as_bytes() == symbol.name()) else { continue };
        ensure!(found.insert(name), "duplicate native export {name}");
        ensure!(offset.get_or_insert(symbol.offset()).0 == symbol.offset().0, "native exports span codegen units");
    }
    ensure!(found.len() == exports.len(), "incomplete native exports");
    Ok(archive.member(offset.unwrap())?.data(data)?)
}

impl Bridge<'_> {
    pub fn publish(
        &self,
        root: &Path,
        exports: &[&str],
        extract: impl FnOnce(&Path, &[u8]) -> Result<Value>,
    ) -> Result<(String, Value)> {
        self.publish_checked(root, exports, false, extract)
    }

    pub fn publish_checked(
        &self,
        root: &Path,
        exports: &[&str],
        llvm_ir: bool,
        extract: impl FnOnce(&Path, &[u8]) -> Result<Value>,
    ) -> Result<(String, Value)> {
        let work = tempfile::tempdir()?;
        let dir = work.path();
        let (program, version) = compiler(dir)?;
        let mut flags = vec![
            "--edition=2024",
            "--target",
            TARGET,
            "--crate-name",
            self.host_crate,
            "--crate-type=staticlib",
            "-Copt-level=3",
            "-Cpanic=abort",
            "-Ccodegen-units=1",
            "-Clto=fat",
            "-Cembed-bitcode=yes",
            "-Cstrip=debuginfo",
        ];
        fs::write(dir.join("host.rs"), self.host)?;
        let mut build = Command::new(program);
        build.current_dir(dir);
        if llvm_ir {
            flags.push("--emit=llvm-ir=host.ll,link=full.a");
            build.args(&flags).arg("host.rs");
        } else {
            build.args(&flags).args(["host.rs", "-o", "full.a"]);
        }
        run(&mut build)?;
        let full = fs::read(dir.join("full.a"))?;
        let original = module(&full, exports)?;
        fs::write(dir.join("unit.o"), original)?;
        let expected = extract(dir, original)?;
        let object = fs::read(dir.join("native.o"))?;
        run(Command::new("llvm-ar").current_dir(dir).args(["rcsD", "native.a", "native.o"]))?;
        let data = fs::read(dir.join("native.a"))?;
        ensure!(module(&data, exports)? == object, "different native object in archive");
        let name = self.name;
        let mut report = archive::Library::inspect(name, &data)?.report();
        report["target"] = json!(TARGET);
        report["rustc"] = json!(version);
        report["rustc_flags"] = json!(flags);
        report["symbols"] = expected;
        report["host_sha256"] = json!(digest_bytes(self.host.as_bytes()));
        report["bindings_sha256"] = json!(digest_bytes(self.bindings.as_bytes()));
        report["boundary"] = json!(self.boundary);
        let stage = tempfile::tempdir_in(root)?;
        let out = stage.path();
        fs::create_dir(out.join("src"))?;
        fs::write(out.join("src/lib.rs"), self.bindings)?;
        fs::write(out.join("host.rs"), self.host)?;
        fs::write(out.join("native.a"), &data)?;
        let metadata = out.join("native.json");
        crate::save_json(&metadata, &report)?;
        let hash = digest_bytes(&data);
        let rules = archive::rules(&hash, &crate::reports::digest(&metadata)?);
        fs::write(
            out.join("BUILD.bazel"),
            format!(
                r#"load("//bazel:rules.bzl", "rattle_library")
load("@rules_cc//cc:cc_import.bzl", "cc_import")
package(default_visibility = ["//visibility:public"])
{rules}rattle_library(
    name = "{name}",
    crate_edition = "2024",
    debug_assertions = False,
    const_eval = True,
    deps = ["//library/std"],
    cc_deps = [":native_{hash}"],
)
"#
            ),
        )?;
        Ok((crate::emit::publish(root, name, stage)?, report))
    }
}

/// Verify every instruction of small native functions that have no
/// relocations or external references. The input object can also contain
/// Rust runtime sections. The extracted object may contain only these entries.
pub fn exact_code(
    data: &[u8],
    isolated: bool,
    entries: impl IntoIterator<Item = (String, Vec<u8>, Value)>,
) -> Result<Value> {
    let object = ElfFile64::<object::LittleEndian>::parse(data)?;
    ensure!(
        object.architecture() == Architecture::X86_64 && object.kind() == ObjectKind::Relocatable,
        "unexpected native architecture or object format"
    );
    let mut sections = BTreeSet::from([".note.GNU-stack".to_string(), ".strtab".into(), ".symtab".into()]);
    let mut symbols = BTreeMap::new();
    let mut indexes = BTreeSet::new();
    for (name, expected, mut description) in entries {
        let text = format!(".text.{name}");
        let sec = object.section_by_name(&text).with_context(|| format!("missing {text}"))?;
        let symbol = object.symbol_by_name(&name).with_context(|| format!("missing {name}"))?;
        ensure!(
            symbol.kind() == SymbolKind::Text
                && symbol.is_global()
                && !symbol.is_weak()
                && symbol.address() == 0
                && symbol.size() == sec.size()
                && symbol.section_index() == Some(sec.index())
                && sec.kind() == SectionKind::Text
                && sec.data()? == expected
                && matches!(sec.flags(),SectionFlags::Elf{sh_flags} if sh_flags==u64::from(elf::SHF_ALLOC|elf::SHF_EXECINSTR))
                && sec.relocations().next().is_none()
                && indexes.insert(symbol.index().0)
                && sections.insert(text),
            "unexpected register sequence, memory access or linkage for {name}"
        );
        description["code_sha256"] = json!(digest_bytes(&expected));
        symbols.insert(name, description);
    }
    if isolated {
        for sec in object.sections() {
            ensure!(sections.remove(sec.name()?), "extra native section {}", sec.name()?);
            if sec.name()? == ".note.GNU-stack" {
                ensure!(
                    matches!(sec.flags(), SectionFlags::Elf { sh_flags: 0 }) && sec.size() == 0,
                    "executable stack request"
                );
            }
        }
        ensure!(sections.is_empty(), "missing native object sections {sections:?}");
        for sym in object.symbols() {
            if matches!(sym.kind(), SymbolKind::File | SymbolKind::Section) && sym.is_local() {
                continue;
            }
            ensure!(indexes.remove(&sym.index().0), "unexpected name in native object: {:?}", sym.name());
        }
        ensure!(indexes.is_empty(), "missing native entries");
    }
    Ok(json!(symbols))
}
