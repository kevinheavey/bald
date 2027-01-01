//! Generated library dependencies. A type shared across crate boundaries
//! must have one definition, even across independent Cargo subgraphs.
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::{fs, path::Path};

#[derive(Clone, Copy, Eq, PartialEq)]
pub enum Boundary {
    Rattle,
    Foreign,
}

pub struct Library {
    pub boundary: Boundary,
    pub name: &'static str,
    pub field: &'static str,
    pub label: String,
}

// One inventory for probing, source-form reports and comparisons.
pub fn libraries(root: &Path, package: &Path) -> Result<Vec<Library>> {
    use crate::byte_machine::operations;
    use crate::{buffers, cpu, errno, forward, initialized::methods, join, path_prefix, slice_ptr, system, vectors};
    use Boundary::{Foreign, Rattle};
    let mut found = Vec::new();
    for (name, field, boundary, label) in [
        (
            operations::NAME,
            "byte_operations_library",
            Rattle,
            dependency(root, package, operations::MANIFEST, operations::NAME)?,
        ),
        (vectors::NAME, "vector_library", Rattle, vectors::dependency(root, package)?),
        (system::NAME, "system_library", Foreign, dependency(root, package, system::MANIFEST, system::NAME)?),
        (
            crate::process_inputs::NAME,
            "process_inputs_library",
            Foreign,
            dependency(root, package, crate::process_inputs::MANIFEST, crate::process_inputs::NAME)?,
        ),
        (cpu::NAME, "cpu_library", Foreign, dependency(root, package, cpu::MANIFEST, cpu::NAME)?),
        (
            crate::linux::NAME,
            "linux_library",
            Foreign,
            dependency(root, package, crate::linux::MANIFEST, crate::linux::NAME)?,
        ),
        (
            crate::volatile::NAME,
            "volatile_library",
            Foreign,
            dependency(root, package, crate::volatile::MANIFEST, crate::volatile::NAME)?,
        ),
        (
            crate::command::NAME,
            "command_library",
            Foreign,
            dependency(root, package, crate::command::MANIFEST, crate::command::NAME)?,
        ),
        (
            crate::byte_store::NAME,
            "byte_store_library",
            Foreign,
            dependency(root, package, crate::byte_store::MANIFEST, crate::byte_store::NAME)?,
        ),
        (
            crate::rename::NAME,
            "rename_library",
            Rattle,
            dependency(root, package, crate::rename::MANIFEST, crate::rename::NAME)?,
        ),
        (errno::NAME, "errno_library", Foreign, dependency(root, package, errno::MANIFEST, errno::NAME)?),
        (methods::NAME, "initialized_library", Rattle, dependency(root, package, methods::MANIFEST, methods::NAME)?),
        (
            path_prefix::NAME,
            "prefix_library",
            Rattle,
            dependency(root, package, path_prefix::MANIFEST, path_prefix::NAME)?,
        ),
        (forward::NAME, "dispatch_library", Rattle, forward::dependency(root, package)?),
        (buffers::NAME, "buffer_library", Rattle, dependency(root, package, buffers::MANIFEST, buffers::NAME)?),
        (
            slice_ptr::NAME,
            "slice_pointer_library",
            Rattle,
            dependency(root, package, slice_ptr::MANIFEST, slice_ptr::NAME)?,
        ),
        (join::NAME, "join_library", Rattle, dependency(root, package, join::MANIFEST, join::NAME)?),
    ] {
        if let Some(label) = label {
            found.push(Library { name, field, boundary, label });
        }
    }
    Ok(found)
}

pub fn publish(root: &Path, name: &str, text: &str) -> Result<String> {
    publish_files(root, name, &[("src/lib.rs", text)])
}

pub fn publish_files(root: &Path, name: &str, files: &[(&str, &str)]) -> Result<String> {
    library(root, name, files, "")
}

pub fn publish_foreign(root: &Path, name: &str, source: &str) -> Result<String> {
    library(root, name, &[("src/lib.rs", source)], "    cc_deps = [],\n")
}

fn library(root: &Path, name: &str, files: &[(&str, &str)], native: &str) -> Result<String> {
    build(root, name, files, native, "", "")
}

pub fn publish_rust_adapter(root: &Path, name: &str, source: &str, adapter: &str, proofs: &str) -> Result<String> {
    let host = format!("{name}_host");
    let rules = format!(
        r#"rust_library(
    name = "{host}",
    srcs = ["host.rs"],
    crate_root = "host.rs",
    edition = "2024",
)
"#
    );
    build(
        root,
        name,
        &[("src/lib.rt", source), ("host.rs", adapter), ("proofs/Lib.antt", proofs)],
        &format!("    rust_deps = [\":{host}\"],\n"),
        "load(\"@rules_rust//rust:defs.bzl\", \"rust_library\")\n",
        &rules,
    )
}

pub(crate) fn build(
    root: &Path,
    name: &str,
    files: &[(&str, &str)],
    native: &str,
    loads: &str,
    rules: &str,
) -> Result<String> {
    let stage = tempfile::tempdir_in(root)?;
    for (relative, text) in files {
        let file = stage.path().join(relative);
        fs::create_dir_all(file.parent().unwrap())?;
        fs::write(file, text)?;
    }
    fs::write(
        stage.path().join("BUILD.bazel"),
        format!(
            r#"load("//bazel:rules.bzl", "rattle_library")
{loads}package(default_visibility = ["//visibility:public"])
{rules}rattle_library(
    name = "{name}",
    crate_edition = "2024",
    debug_assertions = False,
{native}    const_eval = True,
    deps = ["//library/std"],
)
"#
        ),
    )?;
    crate::emit::publish(root, name, stage)
}

pub fn dependency(root: &Path, package: &Path, manifest: &str, name: &str) -> Result<Option<String>> {
    let path = package.join(manifest);
    if !path.try_exists()? {
        return Ok(None);
    }
    ensure!(!path.is_symlink(), "linked {name} manifest");
    let data: Value = serde_json::from_slice(&fs::read(path)?)?;
    let label = data["library"].as_str().with_context(|| format!("missing {name} dependency"))?;
    checked_package(root, label, name)?;
    Ok(Some(label.to_owned()))
}

pub(crate) fn checked_package(root: &Path, label: &str, name: &str) -> Result<std::path::PathBuf> {
    let key = label
        .strip_prefix("//bald_translated/")
        .and_then(|s| s.strip_suffix(&format!("/{name}")))
        .with_context(|| format!("invalid {name} label"))?;
    ensure!(key.len() == 64 && key.bytes().all(|b| b.is_ascii_hexdigit()), "invalid {name} package");
    let folder = root.join(label.trim_start_matches("//"));
    ensure!(!folder.is_symlink() && crate::emit::hash(&folder)? == key, "modified {name} package");
    Ok(folder)
}
