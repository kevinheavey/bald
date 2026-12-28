//! Coordinate isolated GNU LTO plugin sessions and LLVMgold index backends.
//! Isolate LLVMgold's index-only backend because it exits its host. Reuse
//! ordinary codegen resolutions for indexing. Assembly and LLVM tasks use
//! a glibc completion hook or an isolated worker to preserve LLD output names.
mod compile;
pub mod host;
#[cfg(unix)]
mod remote;
use anyhow::{Context, Result, bail, ensure};
use bald_error::implementation::{integer_context as int_context, io_context as io_lit};
use bald_llvm_irsymtab::bitstream::is_thin;
use bald_llvm_lto_types::{TaskId, temporary_path};
use bald_lto::{InputFdPolicy, LtoPlugin};
use bald_lto_abi::OutputKind;
use bald_lto_assembly::{Artifact, IndexedBitcode, combined};
use bald_lto_control::Control;
use std::ffi::c_int;
use std::io::Write;
use std::path::{Path, PathBuf};

const WORKER: &str = "--bald-lto-index-worker";
const MAGIC: &[u8] = b"bald-lto-index\0";

pub struct Plan<'link> {
    pub plugin: String,
    pub options: Vec<String>,
    pub output: String,
    pub kind: OutputKind,
    pub wrap: Vec<String>,
    pub only: bool,
    pub compilation: bool,
    artifact: Artifact,
    completion: std::cell::RefCell<Option<bald_lto_assembly::Registration>>,
    staging: Option<tempfile::TempDir>,
    /// Where a process started for one request reports ([`bald_env::isolated`]).
    pub outcome: Option<PathBuf>,
    native: Option<(String, String)>,
    list: Option<PathBuf>,
    pub inputs: Vec<(usize, String, &'link [u8])>,
}

/// Bald's ThinLTO and output controls, which the host handles itself.
fn host_side(option: &str) -> bool {
    matches!(
        Control::parse(option),
        Some(Control::EmitIndexFiles | Control::NativePrefix(_) | Control::EmitAsm | Control::EmitLlvm)
    )
}

fn index_only(option: &str) -> bool {
    option == "thinlto-index-only" || option.starts_with("thinlto-index-only=")
}

fn raw_output(option: &str) -> bool {
    matches!(option, "emit-asm" | "emit-llvm")
}

/// The `outcome` that a plugin's exit reports to under these options.
pub fn reports_on_exit(options: &[String], outcome: Option<&Path>) -> Option<PathBuf> {
    let exits = bald_lto_assembly::STATUS_HOOK && options.iter().any(|option| index_only(option) || raw_output(option));
    outcome.filter(|_| exits).map(Into::into)
}

impl<'link> Plan<'link> {
    /// Separate host-side options from the arguments LLVMgold understands.
    pub fn take(
        plugin: &str,
        options: &mut Vec<String>,
        output: &Path,
        kind: OutputKind,
        wrap: &[String],
        outcome: Option<&Path>,
    ) -> Option<Self> {
        let emit = options.iter().any(|s| Control::is(s, &[bald_lto_control::ControlKind::EmitIndexFiles]));
        let only = options.iter().any(|s| index_only(s));
        let artifact = Artifact::requested(options, only);
        let assembly = artifact.standalone();
        let needs_worker = !bald_lto_assembly::STATUS_HOOK && outcome.is_some();
        let direct = artifact == Artifact::Default && options.iter().any(|s| raw_output(s));
        if direct && !needs_worker {
            options.retain(|s| !host_side(s));
            return None;
        }
        let list = options.iter().rev().find_map(|s| s.strip_prefix("thinlto-index-only=").map(PathBuf::from));
        let native = options
            .iter()
            .rev()
            .find(|s| {
                matches!(Control::parse(s), Some(Control::NativePrefix(_))) || s.starts_with("thinlto-prefix-replace=")
            })
            .and_then(|s| {
                let Some(Control::NativePrefix(value)) = Control::parse(s) else { return None };
                let (_, rest) = value.split_once(';')?;
                let (new, native) = rest.split_once(';')?;
                (!native.is_empty()).then(|| (new.to_owned(), native.to_owned()))
            });
        options.retain(|s| !host_side(s));
        let compilation = !emit && !only && !assembly && !direct;
        if only && artifact == Artifact::Default && !needs_worker && (native.is_none() || list.is_none()) {
            return None;
        }
        // In indexed mode LLVMgold must still write the index. Its saved
        // optimized stage is the regular output when both hooks are wanted.
        if artifact == Artifact::IndexedBitcode && options.iter().any(|s| s == "save-temps") {
            options.retain(|s| !raw_output(s));
        }
        let mut worker_options = options.clone();
        if assembly {
            for args in [&mut worker_options, &mut *options] {
                args.retain(|s| !s.starts_with("obj-path=") && !index_only(s) && !raw_output(s));
                args.push(if artifact == Artifact::Bitcode { "emit-llvm" } else { "emit-asm" }.to_owned());
            }
        } else if emit && !only && !direct {
            worker_options.push("thinlto-index-only".to_owned());
        }
        if artifact != Artifact::IndexedBitcode {
            options.retain(|s| !index_only(s));
        }
        Some(Self {
            plugin: plugin.to_owned(),
            options: worker_options,
            output: output.display().to_string(),
            kind,
            wrap: wrap.to_vec(),
            only: only || assembly || direct,
            compilation,
            artifact,
            completion: Default::default(),
            staging: None,
            outcome: outcome.map(Into::into),
            native,
            list,
            inputs: Vec::new(),
        })
    }

    pub fn set_section_roots(&mut self, roots: &[String]) {
        self.options.retain(|option| !matches!(Control::parse(option), Some(Control::UsedSection(_))));
        self.options.extend(roots.iter().map(|section| Control::UsedSection(section).to_string()));
    }

    pub fn prepare_assembly(&mut self) -> Result<Option<PathBuf>> {
        if self.artifact == Artifact::Default
            || !bald_lto_assembly::STATUS_HOOK
            || (self.artifact == Artifact::IndexedBitcode && self.native.is_some() && self.list.is_some())
        {
            return Ok(None);
        }
        let directory = tempfile::Builder::new().prefix("bald-lto-assembly-").tempdir()?;
        let output = directory.path().join("assembly");
        self.staging = Some(directory);
        Ok(Some(output))
    }

    /// False means a direct plugin finish now owns assembly publication.
    pub fn emit(&self, resolutions: &[(usize, Vec<c_int>)]) -> Result<bool> {
        if self.compilation {
            return Ok(false);
        }
        // Unlike LLVMgold's emit-llvm, lld's writes the regular module optimized.
        let full = self.artifact == Artifact::Bitcode && self.thin_inputs()? == 0;
        let saved = self.options.iter().any(|option| option == "save-temps");
        if self.artifact.standalone() && !self.inputs.is_empty() && (saved || full) {
            let fused =
                || combined::emit(&self.plugin, &self.options, &self.output, self.kind, &self.inputs, resolutions);
            if (self.wrap.is_empty() && fused()?) || compile::save_stages(self, resolutions, full)? {
                if let Some(dir) = &self.staging {
                    std::fs::remove_dir(dir.path())?;
                }
                return Ok(true);
            }
        }
        if let Some(directory) = &self.staging {
            let prefix = directory.path().join("assembly");
            let completion = if self.artifact == Artifact::IndexedBitcode {
                self.indexed()?.register(
                    directory.path().to_owned(),
                    prefix,
                    self.output.clone().into(),
                    self.outcome.clone(),
                )?
            } else {
                let publication = bald_lto_assembly::Publication {
                    directory: directory.path().to_owned(),
                    files: self.assembly_files(&prefix)?,
                    sidecars: self.saved_stages(&prefix),
                };
                bald_lto_assembly::register(publication, self.outcome.clone())?
            };
            if let Some(completion) = completion {
                *self.completion.borrow_mut() = Some(completion);
                return Ok(false);
            }
        }
        let directory = tempfile::Builder::new().prefix("bald-thin-index-").tempdir()?;
        let path = directory.path().join("request");
        let output = if self.artifact != Artifact::Default {
            directory.path().join("assembly").display().to_string()
        } else {
            self.output.clone()
        };
        let mut file = std::io::BufWriter::new(std::fs::File::create(&path)?);
        compile::request(self, resolutions, &output, &self.options, &mut file)?;
        file.flush()?;
        drop(file);
        run_worker(&path)?;
        if self.artifact != Artifact::Default {
            self.finish_assembly(&output)?;
        }
        if let (Some((prefix, native)), Some(list)) = (&self.native, &self.list) {
            let text = std::fs::read_to_string(list)?;
            let mut out = String::new();
            for line in text.lines() {
                if let Some(suffix) = line.strip_prefix(prefix) {
                    out.push_str(native);
                    out.push_str(suffix);
                } else {
                    out.push_str(line);
                }
                out.push('\n');
            }
            std::fs::write(list, out)?;
        }
        Ok(true)
    }

    /// Some LLVMgold modes (ThinLTO LLVM emission with saved temporaries)
    /// return successfully instead of exiting. Publish once on that path too.
    pub fn finish_direct_output(&self) -> Result<bool> {
        let Some(completion) = self.completion.borrow_mut().take() else {
            return Ok(false);
        };
        // Disarm before publishing: neither a failed publication nor the final
        // process exit may let the registered callback attempt it a second time.
        drop(completion);
        let directory = self.staging.as_ref().context("missing direct LTO output staging")?;
        self.finish_assembly(&directory.path().join("assembly").to_string_lossy())?;
        Ok(true)
    }

    fn thin_inputs(&self) -> Result<usize> {
        self.inputs.iter().try_fold(0, |count, input| Ok(count + usize::from(is_thin(input.2)?)))
    }

    fn indexed(&self) -> Result<IndexedBitcode> {
        if self.options.iter().any(|s| s == "save-temps") {
            return Ok(IndexedBitcode::SavedStages);
        }
        if self.thin_inputs()? < self.inputs.len() {
            return Ok(IndexedBitcode::Module);
        }
        Ok(IndexedBitcode::Discard)
    }

    fn finish_assembly(&self, prefix: &str) -> Result<()> {
        if self.artifact == Artifact::IndexedBitcode {
            return self.indexed()?.publish(prefix.into(), self.output.clone().into());
        }
        bald_lto_assembly::Publication {
            directory: PathBuf::new(),
            files: self.assembly_files(Path::new(prefix))?,
            sidecars: self.saved_stages(Path::new(prefix)),
        }
        .publish()
    }

    fn saved_stages(&self, prefix: &Path) -> Option<(PathBuf, PathBuf)> {
        self.options
            .iter()
            .any(|option| option == "save-temps")
            .then(|| (prefix.to_owned(), PathBuf::from(&self.output)))
    }

    fn assembly_files(&self, prefix: &Path) -> Result<Vec<(PathBuf, PathBuf)>> {
        let partitions = bald_lto_assembly::saved::partitions(&self.options)?;
        if self.artifact == Artifact::Bitcode {
            let last = partitions + u32::try_from(self.thin_inputs()?)?;
            let mut source = prefix.as_os_str().to_owned();
            if last > partitions {
                source.push((last - 1).to_string());
            }
            return Ok(vec![(PathBuf::from(source), PathBuf::from(&self.output))]);
        }
        let mut files = Vec::new();
        let mut task_file = |task: u32, module: &Path| {
            let mut source = prefix.as_os_str().to_owned();
            if task != 0 {
                source.push(task.to_string());
            }
            let target = temporary_path(Path::new(&self.output), module, TaskId(task), "s");
            files.push((PathBuf::from(source), target));
        };
        for task in 0..partitions {
            task_file(task, Path::new("ld-temp.o"));
        }
        let mut task = partitions;
        for (_, name, bytes) in &self.inputs {
            if is_thin(bytes)? {
                task_file(task, Path::new(name));
                task += 1;
            }
        }
        Ok(files)
    }
}

struct Reader<'a>(&'a [u8]);
impl<'a> Reader<'a> {
    fn bytes(&mut self, count: usize) -> Result<&'a [u8]> {
        ensure!(count <= self.0.len(), "truncated ThinLTO index request");
        let (head, rest) = self.0.split_at(count);
        self.0 = rest;
        Ok(head)
    }
    fn number(&mut self) -> Result<usize> {
        usize::try_from(u64::from_le_bytes(self.bytes(8)?.try_into().unwrap()))
            .map_err(|e| int_context(e, "ThinLTO index request value is too large"))
    }
    fn blob(&mut self) -> Result<&'a [u8]> {
        let size = self.number()?;
        self.bytes(size)
    }
    fn string(&mut self) -> Result<String> {
        Ok(std::str::from_utf8(self.blob()?)?.to_owned())
    }
    fn strings(&mut self) -> Result<Vec<String>> {
        (0..self.number()?).map(|_| self.string()).collect()
    }
}

fn run_worker(path: &Path) -> Result<()> {
    let status = std::process::Command::new(std::env::current_exe()?)
        .env_remove("BALD_INTERNAL_VERIFY_OUTPUT")
        .arg(WORKER)
        .arg(path)
        .status()
        .map_err(|error| io_lit(error, "starting ThinLTO index backend"))?;
    ensure!(status.success(), "ThinLTO index backend failed: {status}");
    Ok(())
}
fn worker(path: &Path) -> Result<()> {
    #[cfg(target_os = "linux")]
    bald_lto_process::session::end_with_link();
    let data = std::fs::read(path).map_err(|error| io_lit(error, "reading ThinLTO index request"))?;
    let mut request = Reader(&data);
    ensure!(request.bytes(MAGIC.len())? == MAGIC, "invalid ThinLTO index request");
    let path = request.string()?;
    let output = request.string()?;
    let kind = bald_lto_session_wire::output_kind(request.number()?)?;
    let options = request.strings()?;
    let wrap = request.strings()?;
    let mut plugin = LtoPlugin::load(&path, &options, &output, kind, InputFdPolicy::RetainThroughFinish, &wrap, None)?;
    let mut resolutions = Vec::new();
    for _ in 0..request.number()? {
        let name = request.string()?;
        let bytes = request.blob()?;
        let handle = plugin.claim(&name, bytes)?.context("index backend declined claimed IR")?;
        let symbols = plugin.take_symbols(handle);
        let values: Vec<c_int> =
            (0..request.number()?).map(|_| Ok(c_int::try_from(request.number()?)?)).collect::<Result<_>>()?;
        ensure!(symbols.len() == values.len(), "index backend symbol table changed");
        resolutions.push((handle, values));
    }
    let result_path = if request.0.is_empty() { None } else { Some(PathBuf::from(request.string()?)) };
    ensure!(request.0.is_empty(), "trailing ThinLTO index request data");
    let generated = plugin.finish(resolutions)?;
    if let Some(path) = result_path {
        if path.as_os_str().is_empty() {
            return Ok(());
        }
        return compile::publish(&path, generated);
    }
    // LLVMgold can return after emission when saving ThinLTO temporaries.
    // The parent validates and publishes these outputs before reporting success.
    if options.iter().any(|option| raw_output(option)) {
        return Ok(());
    }
    bail!("ThinLTO index backend returned without completing its index-only run")
}

/// Internal dispatch after response expansion and before normal parsing.
pub fn maybe_run_worker(argv: &[&str]) -> Option<Result<()>> {
    #[cfg(unix)]
    if argv.first().copied() == Some(remote::WORKER) {
        return Some((|| {
            ensure!(argv.len() == 1, "unexpected LTO session arguments");
            remote::serve()
        })());
    }
    if argv.first().copied() != Some(WORKER) {
        return None;
    }
    Some((|| {
        ensure!(argv.len() == 2, "expected one ThinLTO index request path");
        worker(Path::new(argv[1]))
    })())
}

/// The pre-thread CLI worker uses the same protocol as a late exec worker.
#[cfg(unix)]
pub fn serve_session(channel: std::fs::File) -> Result<()> {
    remote::serve_file(channel)
}
