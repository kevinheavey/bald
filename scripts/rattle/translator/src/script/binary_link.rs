//! Preserve a narrow, ordered set of final-link arguments on a single
//! executable. No flags or archives are inherited by library targets.
use super::*;
use crate::reports::digest_bytes;
use object::{
    Architecture, Object, ObjectKind,
    read::{archive::ArchiveFile, elf::ElfFile64},
};

#[cfg(test)]
mod tests;

const DIRECTIVE: &str = "rustc-link-arg-bin";

#[derive(Debug, Clone)]
pub(crate) struct Plan {
    dir: PathBuf,
    target: String,
    options: Vec<String>,
    redirect: Option<Redirect>,
    stdout: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Redirect {
    name: String,
    archive: String,
    selector_hash: String,
    archive_hash: String,
}

fn identifier(s: &str) -> bool {
    let mut bytes = s.bytes();
    bytes.next().is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn archive_name(s: &str) -> bool {
    s.strip_prefix("lib").and_then(|v| v.strip_suffix(".a")).is_some_and(identifier)
}

// Admit just one INPUT directive naming an archive reported by the
// native driver. An arbitrary linker script could reference more files,
// alter section layout, or change the symbol search order.
fn redirect(dir: &Path, subdir: &str) -> Result<(Redirect, Vec<u8>)> {
    ensure!(
        !subdir.is_empty() && subdir.bytes().all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_')),
        "invalid native search directory"
    );
    let folder = dir.join(subdir);
    ensure!(folder.is_dir() && !folder.is_symlink(), "invalid native search directory");
    let mut files = fs::read_dir(&folder)?;
    let file = files.next().context("empty native search directory")??;
    ensure!(file.file_type()?.is_file() && files.next().is_none(), "expected one regular archive selector");
    let name = file.file_name().into_string().map_err(|_| anyhow::anyhow!("non-UTF8 archive"))?;
    ensure!(archive_name(&name), "invalid archive selector");
    let selector = fs::read_to_string(file.path())?;
    let path = selector
        .strip_prefix("INPUT(\"")
        .and_then(|s| s.strip_suffix("\")\n"))
        .context("unsupported native archive selector")?;
    let selected = Path::new(path);
    let archive = selected.file_name().and_then(|v| v.to_str()).context("invalid selected archive")?;
    ensure!(
        selected.is_absolute()
            && archive_name(archive)
            && path.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'/' | b'-' | b'_' | b'.' | b'+')),
        "unexpected archive selection"
    );
    let output = Command::new("cc").arg(format!("-print-file-name={archive}")).output()?;
    ensure!(
        output.status.success()
            && output.stderr.is_empty()
            && output.stdout == format!("{path}\n").as_bytes()
            && selected.is_file()
            && !selected.is_symlink(),
        "archive not supplied by the native driver"
    );
    let data = fs::read(selected)?;
    let object = ArchiveFile::parse(&*data)?;
    ensure!(!object.is_thin(), "thin replacement archive");
    let mut count = 0;
    for member in object.members() {
        let elf = ElfFile64::<object::LittleEndian>::parse(member?.data(&data[..])?)?;
        ensure!(
            elf.is_little_endian()
                && elf.kind() == ObjectKind::Relocatable
                && elf.architecture() == Architecture::X86_64,
            "wrong object in native archive"
        );
        count += 1;
    }
    ensure!(count != 0, "empty replacement archive");
    let evidence = Redirect {
        name,
        archive: archive.into(),
        selector_hash: digest_bytes(selector.as_bytes()),
        archive_hash: digest_bytes(&data),
    };
    Ok((evidence, data))
}

fn read(dir: &Path, target: &str, log: &str) -> Result<Plan> {
    ensure!(
        dir.is_absolute() && dir.is_dir() && !dir.is_symlink() && dir.canonicalize()?.as_os_str() == dir.as_os_str(),
        "invalid build directory"
    );
    let mut options = Vec::new();
    let mut seen = BTreeSet::new();
    let mut search = None;
    for line in log.lines() {
        let Some(value) = line.trim().strip_prefix("cargo:") else { continue };
        let value = value.strip_prefix(':').unwrap_or(value);
        let (key, setting) = value.split_once('=').context("malformed build directive")?;
        if matches!(key, "rerun-if-changed" | "rerun-if-env-changed" | "warning" | "rustc-check-cfg") {
            continue;
        }
        ensure!(key == DIRECTIVE && line.trim() == line, "unexpected build directive {key}");
        let (owner, flag) = setting.split_once('=').context("missing per-binary option")?;
        ensure!(owner == target && seen.insert(flag), "duplicate or mismatched binary link option");
        if let Some(path) = flag.strip_prefix("-L") {
            let subdir = path
                .strip_prefix(dir.to_str().context("non-UTF8 OUT_DIR")?)
                .and_then(|s| s.strip_prefix('/'))
                .context("expected a search directory under OUT_DIR")?;
            ensure!(search.is_none(), "multiple native search directories");
            search = Some(redirect(dir, subdir)?.0);
            options.push(format!("-L$OUT_DIR/{subdir}"));
        } else {
            ensure!(
                matches!(flag, "-Wl,-z,pack-relative-relocs" | "-no-pie")
                    || flag.strip_prefix("-Wl,--export-dynamic-symbol=").is_some_and(identifier),
                "unreviewed binary link option"
            );
            options.push(flag.into());
        }
    }
    ensure!(!options.is_empty(), "empty binary link plan");
    Ok(Plan { dir: dir.into(), target: target.into(), options, redirect: search, stdout: digest_bytes(log.as_bytes()) })
}

// This is a link-only channel. OUT_DIR is deliberately withheld from the
// generated source and from its rustc replay. A source that observes it
// needs the full build-output comparison instead. Cargo can remove check
// metadata between passes, but keeps the matching dep-info file.
fn check_inputs(artifact: &Value, dir: &Path) -> Result<()> {
    let filenames: Vec<PathBuf> = serde_json::from_value(artifact["filenames"].clone())?;
    let [metadata] = filenames.as_slice() else { bail!("ambiguous executable metadata") };
    let stem = metadata
        .file_name()
        .and_then(|n| n.to_str())
        .and_then(|s| s.strip_prefix("lib"))
        .and_then(|s| s.strip_suffix(".rmeta"))
        .context("expected a Cargo check artifact")?;
    let dep = metadata.with_file_name(format!("{stem}.d"));
    let raw = fs::read_to_string(&dep).context("missing executable dep-info")?;
    let root = dir.to_str().context("non-UTF8 build directory")?;
    ensure!(
        dep.is_file()
            && !dep.is_symlink()
            && raw.starts_with(&format!("{}: ", dep.display()))
            && raw.contains(&format!("{}: ", metadata.display()))
            && !raw.contains("# env-dep:OUT_DIR")
            && !raw.contains(root)
            && !root.chars().any(|c| c.is_whitespace() || matches!(c, '\\' | '$' | '#')),
        "binary source uses OUT_DIR or dep-info is incomplete"
    );
    Ok(())
}

pub(super) fn capture(p: &Package, msg: &Value, artifact: &Value) -> Result<Option<Plan>> {
    let dir = PathBuf::from(msg["out_dir"].as_str().context("missing OUT_DIR")?);
    let log = fs::read_to_string(dir.with_file_name("run/stdout"))?;
    if !log
        .lines()
        .any(|l| l.trim().strip_prefix("cargo:").is_some_and(|d| d.trim_start_matches(':').starts_with(DIRECTIVE)))
    {
        return Ok(None);
    }
    let target = artifact["target"]["name"].as_str().context("missing binary target name")?;
    ensure!(
        !p.test
            && p.procedures.is_empty()
            && p.binaries.len() == 1
            && artifact["target"]["kind"] == json!(["bin"])
            && ["cfgs", "env", "linked_libs", "linked_paths"].iter().all(|k| msg[*k] == json!([])),
        "not a link-only build script"
    );
    check_inputs(artifact, &dir)?;
    Ok(Some(read(&dir, target, &log)?))
}

impl Plan {
    pub(crate) fn report(&self) -> Value {
        json!({
            "target":self.target,"arguments":self.options,
            "search_archive":self.redirect.as_ref().map(|r|json!({
                "name":r.name,"archive":r.archive,"selector_sha256":r.selector_hash,"archive_sha256":r.archive_hash
            })),
            "access":"link only, no source OUT_DIR"
        })
    }

    fn recheck(&self) -> Result<Option<Vec<u8>>> {
        let log = fs::read_to_string(self.dir.with_file_name("run/stdout"))?;
        ensure!(digest_bytes(log.as_bytes()) == self.stdout, "binary link instructions changed");
        let mut input = None;
        for flag in &self.options {
            if let Some(subdir) = flag.strip_prefix("-L$OUT_DIR/") {
                let (evidence, bytes) = redirect(&self.dir, subdir)?;
                ensure!(self.redirect.as_ref() == Some(&evidence), "changed search archive");
                input = Some(bytes);
            }
        }
        ensure!(input.is_some() == self.redirect.is_some(), "incoherent archive plan");
        Ok(input)
    }

    pub(crate) fn checked_report(&self) -> Result<Value> {
        self.recheck()?;
        Ok(self.report())
    }

    pub(crate) fn stage(&self, stage: &Path, id: &str) -> Result<(String, Value)> {
        ensure!(
            graph::ident(&self.target) == id && !matches!(id, "link_settings" | "checked_search"),
            "link configuration target mismatch"
        );
        let mut inputs = Vec::new();
        let mut check = String::new();
        if let Some(bytes) = self.recheck()? {
            let selected = self.redirect.as_ref().context("missing native selector")?;
            fs::write(stage.join("search-archive.bin"), bytes)?;
            inputs.push(":checked_search");
            check = format!(
                r#"genrule(
    name = "checked_search",
    srcs = ["search-archive.bin"],
    outs = ["native-search/{}"],
    cmd = "cp $< $@ && (printf '%s\\n' '{}  $@' | sha256sum -c --quiet || {{ echo 'native search archive checksum failed' >&2; exit 1; }})",
)
"#,
                selected.name, selected.archive_hash
            );
        }
        // cc_library propagates these through the native image link.
        // Use the staged archive under its search alias. Never put an
        // absolute Cargo scratch path or a raw build-script string in code.
        let flags = self
            .options
            .iter()
            .map(|s| {
                if s.starts_with("-L$OUT_DIR/") {
                    r#""-L$(BINDIR)/" + package_name() + "/native-search""#.into()
                } else {
                    json!(s).to_string()
                }
            })
            .collect::<Vec<String>>()
            .join(", ");
        let rules = format!(
            r#"load("@rules_cc//cc:cc_library.bzl", "cc_library")
{check}cc_library(
    name = "link_settings",
    additional_linker_inputs = {},
    linkopts = [{flags}],
)
"#,
            json!(inputs)
        );
        let edit = json!({"rule":"executable link options","classification":"foreign",
            "options":self.report(),"rules_sha256":digest_bytes(rules.as_bytes()),
            "limit":"The native link and final executable are unproved. MIR does not check the linked image."});
        crate::save_json(&stage.join("binary-link.json"), &edit)?;
        Ok((rules, edit))
    }
}
