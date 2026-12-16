//! Keep LLVMgold's process-global shutdown out of the linker host.
use super::{Artifact, MAGIC, Plan, is_thin};
use anyhow::{Context, Result};
use bald_lto::GeneratedInputs;
use bald_lto_session_wire::{bytes as blob, number, strings, wide, write_output_kind};
use std::{ffi::c_int, io::Write, path::Path};

pub(super) fn request(
    plan: &Plan<'_>,
    resolutions: &[(usize, Vec<c_int>)],
    output: &str,
    options: &[String],
    file: &mut impl Write,
) -> Result<()> {
    file.write_all(MAGIC)?;
    blob(file, plan.plugin.as_bytes())?;
    blob(file, output.as_bytes())?;
    write_output_kind(file, plan.kind)?;
    strings(file, options)?;
    strings(file, &plan.wrap)?;
    number(file, plan.inputs.len())?;
    for (handle, name, data) in &plan.inputs {
        blob(file, name.as_bytes())?;
        blob(file, data)?;
        let values =
            &resolutions.iter().find(|(index, _)| index == handle).context("missing ThinLTO index resolution")?.1;
        number(file, values.len())?;
        for &value in values {
            wide(file, value as u64)?;
        }
    }
    Ok(())
}

/// LLVMgold treats saving stages and emitting assembly or bitcode as mutually
/// exclusive. Run the saved-stage hooks in isolation with the same resolutions.
/// Keep native objects and unasked stages private; `full` publishes LLD's output.
pub(super) fn save_stages(plan: &Plan<'_>, resolutions: &[(usize, Vec<c_int>)], full: bool) -> Result<bool> {
    let saved = plan.options.iter().any(|option| option == "save-temps");
    let dir = tempfile::Builder::new().prefix("bald-lto-stages-").tempdir()?;
    let path = dir.path().join("request");
    let prefix = if saved { plan.output.clone() } else { dir.path().join("stages").display().to_string() };
    let mut options: Vec<_> = plan.options.iter().filter(|s| !super::raw_output(s)).cloned().collect();
    options.extend((!saved).then(|| "save-temps".to_owned()));
    options.push(format!("obj-path={}", dir.path().join("native").display()));
    let mut file = std::io::BufWriter::new(std::fs::File::create(&path)?);
    request(plan, resolutions, &prefix, &options, &mut file)?;
    blob(&mut file, b"")?;
    file.flush()?;
    drop(file);
    super::run_worker(&path)?;
    if plan.artifact == Artifact::Bitcode {
        let modules = plan.inputs.iter().map(|(_, name, bytes)| Ok((&name[..], is_thin(bytes)?)));
        let output = full.then_some(Path::new(&plan.output));
        bald_lto_assembly::saved::emitted_llvm(&prefix, output, &plan.options, modules)?;
    }
    Ok(full)
}

pub(super) fn publish(path: &Path, generated: GeneratedInputs) -> Result<()> {
    let directory = path.parent().context("LTO compilation result has no directory")?;
    let mut objects = Vec::new();
    for (index, object) in generated.objects.iter().enumerate() {
        let target = directory.join(format!("output-{index}.o"));
        std::fs::copy(object, &target)?;
        objects.push(target.to_str().context("LTO output path is not UTF-8")?.to_owned());
    }
    let paths = generated
        .library_paths
        .iter()
        .map(|path| path.to_str().map(str::to_owned).context("LTO library path is not UTF-8"))
        .collect::<Result<Vec<_>>>()?;
    let mut file = std::io::BufWriter::new(std::fs::File::create(path)?);
    strings(&mut file, &objects)?;
    strings(&mut file, &generated.libraries)?;
    strings(&mut file, &paths)?;
    file.flush()?;
    Ok(())
}
