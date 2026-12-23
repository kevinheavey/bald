//! Link random objects with random lld-link options, with Bald and the pinned
//! lld-link. The Lean checker (`--checker PeLinkRuntimeReplay`, with
//! PeLinkImageReplay beside it) must accept both images. They must then agree
//! on their headers, tables, sections and what each reference reaches.
//!
//! Every section holds a numbered item, so that an image can be read without
//! symbols. The objects are written directly, for x64, ARM64 and i386.
mod options_pe;
pub mod pe_shared;
use anyhow::{Context, Result, bail};
use bald_test_support_fuzz::{Rng, run, symlink};
use options_pe::image::{Image, Report};
use options_pe::model::{Machine, Model};
use options_pe::options;
use pe_shared::{Case, Outcome};
use std::io::Write as _;

/// The report on an image, or why there is none.
fn examine(c: &Case<'_>, m: &Model, image: &str) -> Result<Report> {
    let checker = c.checker.context("this campaign needs --checker PeLinkRuntimeReplay")?;
    let runtime = run(c.cmd(checker).arg(image), 60)?;
    if !runtime.status.success() {
        bail!("the checker refuses it: {}", String::from_utf8_lossy(&runtime.stderr).trim());
    }
    let view = run(c.cmd(checker.with_file_name("PeLinkImageReplay")).arg(image), 60)?;
    let bytes = std::fs::read(c.dir.join(image))?;
    Image::new(m, image.starts_with("ref"), &bytes, serde_json::from_slice(&view.stdout)?)?
        .report(&String::from_utf8_lossy(&runtime.stdout))
}

fn exercise(c: &Case<'_>, r: &mut Rng, out: &mut Outcome) -> Result<()> {
    let mut m = Model::generate(Machine::named(c.arch), r)?;
    let command = options::build(c, &mut m, r)?;
    c.manifest(serde_json::json!({"arguments": command.arguments, "bald": command.bald, "features": m.features}))?;
    let mut links = Vec::new();
    for (candidate, name) in [(false, "ref"), (true, "bald")] {
        out.candidate = candidate;
        // The output is named alike, as some of the tables name it.
        std::fs::create_dir(c.dir.join(name))?;
        let image = format!("{name}/out.exe");
        let mut cmd = if candidate {
            let link = c.dir.join("lld-link");
            symlink(c.bald, &link)?;
            let mut cmd = c.cmd(link);
            cmd.arg("--no-fork").args(&command.bald).env("BALD_CACHE", "0");
            cmd
        } else {
            c.link_cmd(false)
        };
        let output = run(cmd.args(&command.arguments).arg(format!("/out:{image}")), 60)?;
        std::fs::write(c.dir.join(format!("{name}.log")), &output.stderr)?;
        links.push(if output.status.success() {
            Ok(image)
        } else {
            let text = String::from_utf8_lossy(&output.stderr).into_owned();
            Err(text.lines().find(|l| l.contains("error")).unwrap_or(&text).to_owned())
        });
    }
    let (reference, ours) = match (&links[0], &links[1]) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(a), Err(b)) => {
            // For tuning the generator, as the inputs are not kept.
            let log = c.dir.with_file_name("refused.log");
            let mut log = std::fs::OpenOptions::new().create(true).append(true).open(log)?;
            writeln!(log, "{a}\n{b}")?;
            out.rejected = true;
            return Ok(());
        }
        (Err(a), Ok(_)) if a.contains("PLEASE submit a bug report") => {
            out.rejected = true;
            return Ok(());
        }
        // LLD forgets archive members' symbols in discarded sections, even if used,
        // but wants those of associative ones that nothing uses.
        // Bald calls a used one of a whole archive a duplicate.
        (Err(e), Ok(_)) | (Ok(_), Err(e))
            if m.features.contains("discard")
                && (e.contains("undefined symbol")
                    || e.contains("duplicate symbol")
                        && command.arguments.iter().any(|a| a.starts_with("/wholearchive"))) =>
        {
            out.rejected = true;
            return Ok(());
        }
        (Err(a), Ok(_)) => bail!("only the reference refuses: {a}"),
        (Ok(_), Err(b)) => bail!("only Bald refuses: {b}"),
    };
    let reference = examine(c, &m, reference);
    let ours = match (examine(c, &m, ours), &reference) {
        (Ok(ours), _) => ours,
        (Err(error), Ok(_)) => return Err(error.context("Bald's image")),
        // With /force, exports may also be missing.
        (Err(_), Err(_)) if m.features.contains("missing") => {
            out.rejected = true;
            return Ok(());
        }
        (Err(error), Err(other)) => bail!("both images: {error:#}; {other:#}"),
    };
    out.measured = ours.len();
    let reference = reference.context("the reference's image")?;
    let has = |option: &str| command.arguments.iter().any(|x| x == option);
    let mut differences = Vec::new();
    for key in reference.keys().chain(ours.keys()).collect::<std::collections::BTreeSet<_>>() {
        let (a, b) = (reference.get(key), ours.get(key));
        // LLD stamps the time unless told otherwise, where Bald writes zero. Hashes differ.
        if key == "timestamp" && !has("/timestamp:12345678") {
            continue;
        }
        // LLD goes through the members of a /start-lib depth first.
        if key.starts_with("order") && has("/start-lib") {
            continue;
        }
        // Bald raises it for a section that needs more.
        if key == "sectionAlign" && m.features.contains("coarse") {
            continue;
        }
        // Bald puts x64 programs that need low addresses at one.
        if key == "base" && has("/largeaddressaware:no") && !has("/dll") && m.machine == Machine::X64 {
            continue;
        }
        // LLD takes the first section's permissions, where Bald may merge a
        // writable one before it.
        if let (Some(a), Some(b)) = (a, b)
            && key.starts_with("item")
            && m.features.contains("merge")
            && a.replacen(" 40000000:", " c0000000:", 1) == *b
        {
            continue;
        }
        if a != b {
            differences.push(format!("{key}:\n  lld  {}\n  bald {}", text(a), text(b)));
        }
    }
    let size = |name: &str| std::fs::metadata(c.dir.join(name)).map(|m| m.len());
    let (theirs, own) = (size("ref/out.exe")?, size("bald/out.exe")?);
    // Room for one more alignment of each section, and for what LLD leaves out.
    // An incremental link, also with /debug, leaves room for what changes later.
    let incremental = has("/debug") || has("/debug:symtab") || has("/debug:dwarf");
    if own > theirs + 0x10000 && !incremental && !command.bald.iter().any(|x| x == "--incremental") {
        differences.push(format!("the size of the file: {theirs} by LLD, {own} by Bald"));
    }
    if !differences.is_empty() {
        bail!("the images disagree on {}", differences.join("\n"));
    }
    Ok(())
}

fn text(value: Option<&String>) -> &str {
    value.map_or("nothing", String::as_str)
}

fn main() -> std::process::ExitCode {
    pe_shared::launch("options-pe", exercise)
}
