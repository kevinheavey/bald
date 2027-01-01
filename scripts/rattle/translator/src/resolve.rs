//! Run the pinned Rust compiler on staged sources.
use crate::graph::{Graph, Package, TARGET, ident};
use anyhow::{Context, Result, ensure};
use std::{
    collections::BTreeSet,
    path::{Path, PathBuf},
    process::Command,
};
mod bindings;
mod cpu;
mod named_view;
pub(crate) use bindings::{CallCheck, call_arguments};

// Build the adapters lazily, but pin their sources when building the
// translator. A full capture can run for an hour before it needs the second
// adapter. The source digests in the manifest must cover that exact code.
pub(crate) const INSPECT: &[u8] = include_bytes!("../compiler/resolve.rs");
pub(crate) const CAPTURE: &[u8] = include_bytes!("../compiler/reach.rs");
pub(crate) const WIDTHS: &[u8] = include_bytes!("../compiler/widths.rs");

// Embed each module exactly once. The compiler staging directory and
// the run's source digests must both use this same list.
pub(crate) const MODULES: &[(&str, &[u8])] = &[
    ("assoc_cycle", include_bytes!("../compiler/assoc_cycle.rs")),
    ("binding_callees", include_bytes!("../compiler/binding_callees.rs")),
    ("binding_arrays", include_bytes!("../compiler/binding_arrays.rs")),
    ("binding_direct", include_bytes!("../compiler/binding_direct.rs")),
    ("binding_inline", include_bytes!("../compiler/binding_inline.rs")),
    ("binding_records", include_bytes!("../compiler/binding_records.rs")),
    ("binding_words", include_bytes!("../compiler/binding_words.rs")),
    ("binding_expansion", include_bytes!("../compiler/binding_expansion.rs")),
    ("aliases", include_bytes!("../compiler/aliases.rs")),
    ("binding_exports", include_bytes!("../compiler/binding_exports.rs")),
    ("binding_traits", include_bytes!("../compiler/binding_traits.rs")),
    ("binding_views", include_bytes!("../compiler/binding_views.rs")),
    ("bindings", include_bytes!("../compiler/bindings.rs")),
    ("boolean", include_bytes!("../compiler/boolean.rs")),
    ("boolean_value", include_bytes!("../compiler/boolean_value.rs")),
    ("borrowed", include_bytes!("../compiler/borrowed.rs")),
    ("named_view", include_bytes!("../compiler/named_view.rs")),
    ("slice_owner", include_bytes!("../compiler/slice_owner.rs")),
    ("bounds", include_bytes!("../compiler/bounds.rs")),
    ("bulk", include_bytes!("../compiler/bulk.rs")),
    ("os_collect", include_bytes!("../compiler/os_collect.rs")),
    ("cow_owner", include_bytes!("../compiler/cow_owner.rs")),
    ("predicate", include_bytes!("../compiler/predicate.rs")),
    ("precedence", include_bytes!("../compiler/precedence.rs")),
    ("slice_receiver", include_bytes!("../compiler/slice_receiver.rs")),
    ("box_locals", include_bytes!("../compiler/box_locals.rs")),
    ("box_slice", include_bytes!("../compiler/box_slice.rs")),
    ("buffers", include_bytes!("../compiler/buffers.rs")),
    ("borrow_input", include_bytes!("../compiler/borrow_input.rs")),
    ("byte_calls", include_bytes!("../compiler/byte_calls.rs")),
    ("byte_clone", include_bytes!("../compiler/byte_clone.rs")),
    ("byte_machine", include_bytes!("../compiler/byte_machine.rs")),
    ("word_cursor", include_bytes!("../compiler/word_cursor.rs")),
    ("byte_strings", include_bytes!("../compiler/byte_strings.rs")),
    ("byte_view", include_bytes!("../compiler/byte_view.rs")),
    ("enum_views", include_bytes!("../compiler/enum_views.rs")),
    ("equality", include_bytes!("../compiler/equality.rs")),
    ("cpu", include_bytes!("../compiler/cpu.rs")),
    ("element_index", include_bytes!("../compiler/element_index.rs")),
    ("defaults", include_bytes!("../compiler/defaults.rs")),
    ("integer_defaults", include_bytes!("../compiler/integer_defaults.rs")),
    ("scalar_values", include_bytes!("../compiler/scalar_values.rs")),
    ("scalar_clients", include_bytes!("../compiler/scalar_clients.rs")),
    ("array_projection", include_bytes!("../compiler/array_projection.rs")),
    ("public_path", include_bytes!("../compiler/public_path.rs")),
    ("derive", include_bytes!("../compiler/derive.rs")),
    ("drop_slices", include_bytes!("../compiler/drop_slices.rs")),
    ("erased_callback", include_bytes!("../compiler/erased_callback.rs")),
    ("extend", include_bytes!("../compiler/extend.rs")),
    ("identity", include_bytes!("../compiler/identity.rs")),
    ("family", include_bytes!("../compiler/family.rs")),
    ("fn_storage", include_bytes!("../compiler/fn_storage.rs")),
    ("forward", include_bytes!("../compiler/forward.rs")),
    ("imports", include_bytes!("../compiler/imports.rs")),
    ("initialized", include_bytes!("../compiler/initialized.rs")),
    ("join", include_bytes!("../compiler/join.rs")),
    ("join_payload", include_bytes!("../compiler/join_payload.rs")),
    ("layout_cleanup", include_bytes!("../compiler/layout_cleanup.rs")),
    ("layout_queries", include_bytes!("../compiler/layout_queries.rs")),
    ("linux", include_bytes!("../compiler/linux.rs")),
    ("local_impl", include_bytes!("../compiler/local_impl.rs")),
    ("locations", include_bytes!("../compiler/locations.rs")),
    ("once_eq", include_bytes!("../compiler/once_eq.rs")),
    ("opaque", include_bytes!("../compiler/opaque.rs")),
    ("overlap", include_bytes!("../compiler/overlap.rs")),
    ("owned_variant", include_bytes!("../compiler/owned_variant.rs")),
    ("packed", include_bytes!("../compiler/packed.rs")),
    ("process", include_bytes!("../compiler/process.rs")),
    ("closure_fields", include_bytes!("../compiler/closure_fields.rs")),
    ("closure_index", include_bytes!("../compiler/closure_index.rs")),
    ("foreign_pointer", include_bytes!("../compiler/foreign_pointer.rs")),
    ("cyclic", include_bytes!("../compiler/cyclic.rs")),
    ("slice_forward", include_bytes!("../compiler/slice_forward.rs")),
    ("command", include_bytes!("../compiler/command.rs")),
    ("command_child", include_bytes!("../compiler/command_child.rs")),
    ("command_hook", include_bytes!("../compiler/command_hook.rs")),
    ("command_reap", include_bytes!("../compiler/command_reap.rs")),
    ("command_store", include_bytes!("../compiler/command_store.rs")),
    ("command_status", include_bytes!("../compiler/command_status.rs")),
    ("command_text", include_bytes!("../compiler/command_text.rs")),
    ("command_retry", include_bytes!("../compiler/command_retry.rs")),
    ("projection", include_bytes!("../compiler/projection.rs")),
    ("promoted", include_bytes!("../compiler/promoted.rs")),
    ("whole_receiver", include_bytes!("../compiler/whole_receiver.rs")),
    ("receiver_callbacks", include_bytes!("../compiler/receiver_callbacks.rs")),
    ("receiver_views", include_bytes!("../compiler/receiver_views.rs")),
    ("ref_delegates", include_bytes!("../compiler/ref_delegates.rs")),
    ("raw_fd", include_bytes!("../compiler/raw_fd.rs")),
    ("ref_flow", include_bytes!("../compiler/ref_flow.rs")),
    ("query_ref", include_bytes!("../compiler/query_ref.rs")),
    ("range_index", include_bytes!("../compiler/range_index.rs")),
    ("scale", include_bytes!("../compiler/scale.rs")),
    ("slice_output", include_bytes!("../compiler/slice_output.rs")),
    ("shared_array", include_bytes!("../compiler/shared_array.rs")),
    ("shared_callback", include_bytes!("../compiler/shared_callback.rs")),
    ("slice_calls", include_bytes!("../compiler/slice_calls.rs")),
    ("slice_params", include_bytes!("../compiler/slice_params.rs")),
    ("byte_steps", include_bytes!("../compiler/byte_steps.rs")),
    ("slice_ptr", include_bytes!("../compiler/slice_ptr.rs")),
    ("slice_storage", include_bytes!("../compiler/slice_storage.rs")),
    ("standard", include_bytes!("../compiler/standard.rs")),
    ("storage", include_bytes!("../compiler/storage.rs")),
    ("process_inputs", include_bytes!("../compiler/process_inputs.rs")),
    ("startup", include_bytes!("../compiler/startup.rs")),
    ("system", include_bytes!("../compiler/system.rs")),
    ("test_checks", include_bytes!("../compiler/test_checks.rs")),
    ("vector_controls", include_bytes!("../compiler/vector_controls.rs")),
    ("vectors", include_bytes!("../compiler/vectors.rs")),
    ("volatile", include_bytes!("../compiler/volatile.rs")),
    ("widths", WIDTHS),
    ("vec_mut", include_bytes!("../compiler/vec_mut.rs")),
    ("vec_pointer", include_bytes!("../compiler/vec_pointer.rs")),
];

/// cargo run supplies the translator's own package environment. Never
/// let env! in the input library read values belonging to the translator.
pub fn configure_cargo(c: &mut Command, p: &Package) {
    for (key, _) in std::env::vars_os() {
        if key.to_str().is_some_and(|k| k == "OUT_DIR" || k == "CARGO" || k.starts_with("CARGO_") && k != "CARGO_HOME")
        {
            c.env_remove(key);
        }
    }
    for (key, flag) in [("debug_assertions", "debug-assertions"), ("overflow_checks", "overflow-checks")] {
        if let Some(enabled) = p.profile[key].as_bool() {
            c.arg(format!("-C{flag}={}", if enabled { "yes" } else { "no" }));
        }
    }
    c.args(features(p)).envs(&p.cargo_env).envs(crate::script::environment(p));
}

fn features(p: &Package) -> impl Iterator<Item = String> + '_ {
    p.features
        .iter()
        .map(|f| format!("--cfg=feature={f:?}"))
        .chain(p.script.iter().flat_map(|s| s.cfgs.iter().map(|cfg| format!("--cfg={cfg}"))))
}
pub enum Layer {
    Original,
    Forwarded,
    Combined,
    Scalars,
    Arrays,
    Packed,
    SliceOutput,
    Records,
    ByteStrings,
}

#[derive(Clone, Copy)]
pub(crate) enum BodyRule {
    ByteSteps,
    Closure,
    OsCalls,
    Queries,
}

type TestInputs = std::cell::RefCell<std::collections::BTreeMap<PathBuf, crate::test_scope::dev::Inputs>>;

pub struct Resolver<'a> {
    dir: std::sync::Arc<tempfile::TempDir>,
    sysroot: PathBuf,
    graph: &'a Graph,
    any_macros: bool,
    pub(crate) default_clones: BTreeSet<String>,
    pub(crate) hosted: BTreeSet<String>,
    views: std::cell::RefCell<Option<named_view::Projected>>,
    tests: TestInputs,
    replay: Option<&'a TestInputs>,
}

// Rechecks intentionally start with a fresh metadata directory. Only the
// adapter executable is independent of the graph. Its sources are embedded
// in this process. Never search a directory of earlier runs for executables.
struct DriverImage {
    sysroot: PathBuf,
    rustc: String,
    bytes: Vec<u8>,
}
#[expect(
    clippy::disallowed_types,
    reason = "the standalone translator must bootstrap without bald-par or the Rayon fork it inspects"
)]
static DRIVER: std::sync::Mutex<Option<DriverImage>> = std::sync::Mutex::new(None);
fn checked(c: &mut Command) -> Result<String> {
    // A long-type side file contains a randomized suffix and is lost
    // with the scratch build. Keep the full type in the diagnostic.
    if c.get_envs().any(|(k, v)| k == "RUSTC_BOOTSTRAP" && v.is_some_and(|s| s == "1")) {
        c.arg("-Zwrite-long-types-to-disk=no");
    }
    let out = c.output()?;
    ensure!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    Ok(String::from_utf8(out.stdout)?)
}
impl<'a> Resolver<'a> {
    pub(crate) fn reference_graph(&self) -> &'a Graph {
        self.graph
    }

    pub fn new(graph: &'a Graph) -> Result<Self> {
        let sysroot = checked(Command::new("rustc").args(["--print", "sysroot"]))?;
        Ok(Self::in_directory(graph, sysroot.trim().into(), tempfile::tempdir()?.into()))
    }
    fn in_directory(graph: &'a Graph, sysroot: PathBuf, dir: std::sync::Arc<tempfile::TempDir>) -> Self {
        let any_macros = graph.values().any(|p| !p.procedures.is_empty());
        Self {
            dir,
            sysroot,
            graph,
            any_macros,
            default_clones: BTreeSet::new(),
            hosted: BTreeSet::new(),
            views: Default::default(),
            tests: Default::default(),
            replay: None,
        }
    }

    // Re-export checks rebuild all normal metadata, including the
    // provider. Borrow only locked test inputs from the original
    // resolver. The provider's metadata must never be borrowed here.
    pub(crate) fn for_binding_replay(graph: &'a Graph, original: &'a Resolver<'_>) -> Result<Self> {
        let mut check = Self::new(graph)?;
        check.replay = Some(&original.tests);
        Ok(check)
    }

    pub fn for_translation(graph: &'a Graph, order: &[String]) -> Result<Self> {
        let mut r = Self::new(graph)?;
        r.default_clones = crate::forward::defaults::demands(graph, order, &r);
        Ok(r)
    }

    pub fn macro_names(&self, p: &Package) -> Result<BTreeSet<String>> {
        if !self.any_macros && p.procedures.is_empty() {
            return Ok(BTreeSet::new());
        }
        Ok(crate::procedures::tools(self.graph, p)?.into_keys().map(str::to_owned).collect())
    }

    pub fn host_tools(&self, c: &mut Command, p: &Package, direct: bool) -> Result<()> {
        if self.any_macros || !p.procedures.is_empty() {
            crate::procedures::attach(c, self.graph, p, direct)?;
        }
        Ok(())
    }
    pub fn supply_tests(&self, id: &str, p: &Package) -> Result<bool> {
        if let Some(previous) = self.tests.borrow().get(&p.src) {
            previous.verify(p)?;
            return Ok(false);
        }
        if let Some(inputs) =
            crate::test_scope::dev::capture(id, p, self.graph, &self.dir.path().join("dev-build"), &self.sysroot)?
        {
            self.tests.borrow_mut().insert(p.src.clone(), inputs);
            return Ok(true);
        }
        Ok(false)
    }
    pub fn test_evidence(&self, p: &Package) -> Result<Option<serde_json::Value>> {
        let cache = self.tests.borrow();
        let Some(inputs) = cache.get(&p.src) else { return Ok(None) };
        inputs.verify(p)?;
        Ok(Some(inputs.evidence.clone()))
    }
    pub fn translated_tests(
        &self,
        p: &Package,
        root: &Path,
        labels: &std::collections::BTreeMap<String, String>,
    ) -> Result<std::collections::BTreeMap<String, String>> {
        let cache = self.tests.borrow();
        let inputs = cache.get(&p.src).context("missing test inputs")?;
        inputs.verify(p)?;
        inputs.translated(root, self.graph, labels)
    }
    // A registry dependency's own tests can require one of its default
    // features even when the selected application turns defaults off.
    // Only retry after independently reproducing a narrowly identified
    // diagnostic on the original source. Never affect a selected test unit.
    pub fn supply_feature_test(&self, id: &str, p: &Package) -> Result<bool> {
        if self.tests.borrow().contains_key(&p.src) || !crate::test_scope::dev::gated::eligible(p) {
            return Ok(false);
        }
        self.check_lints(id, p, &p.src, false)?;
        let errors = self.selected_test_errors(id, p, &p.src)?;
        let Some(inputs) = crate::test_scope::dev::gated::capture(
            id,
            p,
            self.graph,
            &self.dir.path().join("feature-check"),
            &self.sysroot,
            &errors,
        )?
        else {
            return Ok(false);
        };
        self.tests.borrow_mut().insert(p.src.clone(), inputs);
        Ok(true)
    }
    pub fn check_selected_test_failure(&self, id: &str, p: &Package, src: &Path) -> Result<()> {
        let cache = self.tests.borrow();
        if let Some(extra) = cache.get(&p.src)
            && let Some(gate) = &extra.gate
        {
            extra.verify(p)?;
            gate.recheck(src, &self.selected_test_errors(id, p, src)?)?;
        }
        Ok(())
    }
    fn selected_test_errors(&self, id: &str, p: &Package, src: &Path) -> Result<Vec<serde_json::Value>> {
        let mut cmd = Command::new("rustc");
        self.configure_root(&mut cmd, id, p, src)?;
        cmd.arg("--test");
        self.errors(cmd)
    }
    fn with_tests(&self, cmd: &mut Command, p: &Package) -> Result<()> {
        cmd.arg("--test");
        if let Some(inputs) = self.replay {
            ensure!(self.tests.borrow().is_empty(), "conflicting replay test inputs");
            if let Some(extra) = inputs.borrow().get(&p.src) {
                // Shared helpers resolve their regular dependencies from
                // this command's fresh paths. A substitute provider for a
                // feature-gated check would bypass the projected interface.
                ensure!(extra.gate.is_none(), "unsupported gated tests in a binding replay");
                extra.attach(cmd, p)?;
            }
        } else if let Some(extra) = self.tests.borrow().get(&p.src) {
            extra.attach(cmd, p)?;
        }
        Ok(())
    }
    fn configure(&self, c: &mut Command, id: &str, p: &Package, src: &Path) -> Result<()> {
        self.configure_mode(c, id, p, src, false)
    }
    fn configure_mode(&self, c: &mut Command, id: &str, p: &Package, src: &Path, test: bool) -> Result<()> {
        c.arg("--cap-lints=allow");
        self.configure_root_mode(c, id, p, src, test)
    }
    fn configure_root_mode(&self, c: &mut Command, id: &str, p: &Package, src: &Path, test: bool) -> Result<()> {
        let alternate = test.then(|| self.tests.borrow().get(&p.src).and_then(|t| t.test_provider())).flatten();
        self.configure_supplier(c, id, p, src, alternate.as_ref().map(|(key, path)| (key.as_str(), path.as_path())))?;
        if test {
            self.with_tests(c, p)?;
        }
        Ok(())
    }
    pub fn check_lints(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<()> {
        let mut c = Command::new("rustc");
        self.configure_root_mode(&mut c, id, p, src, test)?;
        checked(c.arg("--emit=metadata").arg("-o").arg(self.dir.path().join("checked.rmeta")))?;
        Ok(())
    }

    // Request rustc's own deletion suggestions. The actual lint check is
    // still run on the completed sources at their original severity.
    pub fn unused_imports(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<Vec<serde_json::Value>> {
        let mut c = Command::new("rustc");
        self.configure_mode(&mut c, id, p, src, test)?;
        self.unused_spans(c)
    }
    fn unused_diagnostics(&self, mut c: Command) -> Result<Vec<serde_json::Value>> {
        let output = c
            .args(["--emit=metadata", "--force-warn=unused-imports", "--error-format=json", "-o"])
            .arg(self.dir.path().join("unused.rmeta"))
            .output()?;
        ensure!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let mut diagnostics = vec![];
        for line in String::from_utf8(output.stderr)?.lines() {
            let diagnostic: serde_json::Value = serde_json::from_str(line)?;
            if diagnostic["code"]["code"] == "unused_imports" {
                diagnostics.push(diagnostic);
            }
        }
        Ok(diagnostics)
    }
    fn unused_spans(&self, c: Command) -> Result<Vec<serde_json::Value>> {
        let mut spans = vec![];
        for diagnostic in self.unused_diagnostics(c)? {
            for note in diagnostic["children"].as_array().context("missing lint details")? {
                if let Some([s]) = note["spans"].as_array().map(Vec::as_slice)
                    && s["suggestion_applicability"] == "MachineApplicable"
                    && s["suggested_replacement"] == ""
                    && s["expansion"].is_null()
                {
                    spans.push(s.clone());
                }
            }
        }
        Ok(spans)
    }
    pub fn owner_diagnostics(&self, id: &str, p: &Package) -> Result<Vec<serde_json::Value>> {
        self.library_errors(id, p, &p.src, true)
    }
    pub fn library_errors(
        &self,
        id: &str,
        p: &Package,
        src: &Path,
        deny_warnings: bool,
    ) -> Result<Vec<serde_json::Value>> {
        let mut c = Command::new("rustc");
        self.configure_root(&mut c, id, p, src)?;
        if deny_warnings {
            c.arg("-Dwarnings");
        }
        self.errors(c)
    }
    fn errors(&self, mut c: Command) -> Result<Vec<serde_json::Value>> {
        let output = c
            .args(["--emit=metadata", "--error-format=json", "-o"])
            .arg(self.dir.path().join("owner.rmeta"))
            .output()?;
        if output.status.success() {
            return Ok(Vec::new());
        }
        let stderr = String::from_utf8(output.stderr)?;
        let mut errors = Vec::new();
        for line in stderr.lines() {
            let v: serde_json::Value = serde_json::from_str(line)?;
            if v["level"] == "error" && !v["message"].as_str().is_some_and(|s| s.starts_with("aborting due to ")) {
                errors.push(v);
            }
        }
        ensure!(output.status.code() == Some(1) && !errors.is_empty(), "library check failed: {stderr}");
        Ok(errors)
    }
    fn configure_root(&self, c: &mut Command, id: &str, p: &Package, src: &Path) -> Result<()> {
        self.configure_supplier(c, id, p, src, None)
    }
    fn configure_supplier(
        &self,
        c: &mut Command,
        id: &str,
        p: &Package,
        src: &Path,
        binding: Option<(&str, &Path)>,
    ) -> Result<()> {
        let tmp = self.dir.path();
        configure_cargo(c, p);
        self.host_tools(c, p, true)?;
        let (kind, source) = if p.binaries.is_empty() {
            ("--crate-type=lib", "lib.rs")
        } else {
            ensure!(p.binaries.len() == 1 && p.binaries.contains(&p.src.join("main.rs")), "unsupported binary target");
            ("--crate-type=bin", "main.rs")
        };
        c.args(["--edition", &p.edition, "--target", TARGET, "--crate-name", id, kind])
            .arg(src.join(source))
            .arg("-L")
            .arg(format!("dependency={}", tmp.display()));
        for dep in &p.deps {
            let d = ident(dep);
            let path = match binding {
                Some((name, path)) if dep == name => path.to_owned(),
                _ => self.original_metadata(&d, &self.graph[dep])?,
            };
            c.arg("--extern").arg(format!("{}={}", p.extern_name(dep), path.display()));
        }
        self.attach_helpers(c, id, p, src)
    }

    /// A terminal Cargo binary has no lib.rs or downstream Rust metadata.
    /// Resolve it as an executable using the original dependency metadata.
    pub(crate) fn entry(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let mut cmd = self.driver()?;
        cmd.env("RUSTC_BOOTSTRAP", "1").arg("--bald-entry").arg("--sysroot").arg(&self.sysroot);
        self.configure_mode(&mut cmd, id, p, src, test)?;
        checked(&mut cmd)
    }

    fn attach_helpers(&self, cmd: &mut Command, id: &str, p: &Package, src: &Path) -> Result<()> {
        use crate::{buffers, cpu, join};
        if src == p.src {
            return Ok(());
        }
        let package = src.parent().context("missing package")?;
        for (manifest, name, source) in [
            (buffers::MANIFEST, buffers::NAME, buffers::SOURCE),
            (crate::slice_ptr::MANIFEST, crate::slice_ptr::NAME, crate::slice_ptr::REFERENCE),
            (crate::byte_store::MANIFEST, crate::byte_store::NAME, crate::byte_store::REFERENCE),
            (crate::rename::MANIFEST, crate::rename::NAME, crate::rename::REFERENCE),
            (crate::errno::MANIFEST, crate::errno::NAME, crate::errno::REFERENCE),
            (
                crate::initialized::methods::MANIFEST,
                crate::initialized::methods::NAME,
                crate::initialized::methods::SOURCE,
            ),
            (crate::path_prefix::MANIFEST, crate::path_prefix::NAME, crate::path_prefix::REFERENCE),
            (join::MANIFEST, join::NAME, join::SOURCE),
            (cpu::MANIFEST, cpu::NAME, cpu::REFERENCE),
            (crate::linux::MANIFEST, crate::linux::NAME, crate::linux::REFERENCE),
            (crate::volatile::MANIFEST, crate::volatile::NAME, crate::volatile::REFERENCE),
            (crate::command::MANIFEST, crate::command::NAME, crate::command::REFERENCE),
            (crate::process_inputs::MANIFEST, crate::process_inputs::NAME, crate::process_inputs::REFERENCE),
        ] {
            if !package.join(manifest).try_exists()? {
                continue;
            }
            ensure!(id != name && !self.graph.keys().any(|key| ident(key) == name), "{name} dependency name conflict");
            // Include these in the search path for downstream overlays too.
            let dir = self.dir.path();
            let lib = dir.join(format!("lib{name}.rmeta"));
            if !lib.try_exists()? {
                let input = dir.join(format!("{name}.rs"));
                std::fs::write(&input, source)?;
                Self::dispatch_metadata(
                    Command::new("rustc")
                        .args(["--edition=2024", "--target", TARGET, "--crate-name", name, "--crate-type=lib"])
                        .arg(&input),
                    &lib,
                )?;
            }
            cmd.arg("--extern").arg(format!("{name}={}", lib.display()));
        }
        Ok(())
    }

    // The native executable still uses the original optimized rlibs.
    // Every metadata-only dependency of a dispatch query also needs its
    // pre-inlining MIR. Otherwise rustc can type-check a call to a generic
    // helper but cannot inspect its concrete instantiations.
    fn dispatch_metadata(cmd: &mut Command, path: &Path) -> Result<()> {
        let pending = path.with_extension("pending.rmeta");
        checked(
            cmd.env("RUSTC_BOOTSTRAP", "1")
                .args(["-Zalways-encode-mir=yes", "-Zmir-opt-level=0", "--emit=metadata"])
                .arg("-o")
                .arg(&pending),
        )?;
        std::fs::rename(pending, path)?;
        Ok(())
    }

    fn original_metadata(&self, id: &str, p: &Package) -> Result<PathBuf> {
        let path = self.dir.path().join(format!("lib{id}.rmeta"));
        if !path.try_exists()? {
            let mut cmd = Command::new("rustc");
            self.configure(&mut cmd, id, p, &p.src)?;
            Self::dispatch_metadata(&mut cmd, &path)?;
        }
        Ok(path)
    }
    pub fn check_exports(&self, roots: &BTreeSet<String>, source: &Path) -> Result<()> {
        let mut cmd = Command::new("rustc");
        cmd.args([
            "--edition=2024",
            "--target",
            TARGET,
            "--crate-name",
            "rt_abi_check",
            "--crate-type=lib",
            "--emit=metadata",
            "-Dimproper_ctypes",
            "-Dimproper_ctypes_definitions",
            "-Dunsafe_op_in_unsafe_fn",
        ])
        .arg(source)
        .arg("-L")
        .arg(format!("dependency={}", self.dir.path().display()));
        for root in roots {
            let id = ident(root);
            let p = &self.graph[root];
            self.host_tools(&mut cmd, p, false)?;
            let metadata = self.original_metadata(&id, p)?;
            cmd.arg("--extern").arg(format!("{id}={}", metadata.display()));
        }
        checked(cmd.arg("-o").arg(self.dir.path().join("abi.rmeta")))?;
        Ok(())
    }

    // Each change to an exported type or method gets its own metadata.
    // A consumer sees the newest available layer for each dependency.
    fn layers(&self, stage: &Path) -> Vec<PathBuf> {
        let tmp = self.dir.path();
        let mut paths = vec![tmp.to_owned()];
        for name in ["forward", "boolean", "scalars", "arrays", "packed", "slice_output", "records", "byte_strings"] {
            if paths.last().is_some_and(|dir| dir == stage) {
                break;
            }
            paths.push(tmp.join(name));
        }
        assert_eq!(paths.last().unwrap(), stage);
        paths.reverse();
        paths
    }

    fn support(&self, cmd: &mut Command) {
        let name = crate::forward::NAME;
        let helper = self.dir.path().join("forward").join(format!("lib{name}.rmeta"));
        cmd.arg("--extern").arg(format!("{name}={}", helper.display()));
    }

    fn overlay<'r>(
        &'r self,
        stage: &'r Path,
        id: &'r str,
        p: &'r Package,
        src: &'r Path,
        binding: Option<(&'r str, &'r Path)>,
    ) -> impl Fn(Command, bool) -> Result<Command> + 'r {
        let paths = self.layers(stage);
        move |mut cmd, test| {
            configure_cargo(&mut cmd, p);
            self.host_tools(&mut cmd, p, true)?;
            cmd.args([
                "--edition",
                &p.edition,
                "--target",
                TARGET,
                "--crate-name",
                id,
                "--crate-type=lib",
                "-Zmir-opt-level=0",
                "-Zalways-encode-mir=yes",
            ])
            .arg(src.join("lib.rs"));
            for path in &paths {
                cmd.arg("-L").arg(format!("dependency={}", path.display()));
            }
            for dep in &p.deps {
                let d = ident(dep);
                if let Some((name, lib)) = binding
                    && dep == name
                {
                    cmd.arg("--extern").arg(format!("{}={}", p.extern_name(dep), lib.display()));
                    continue;
                }
                let lib = format!("lib{d}.rmeta");
                let path = paths
                    .iter()
                    .map(|dir| dir.join(&lib))
                    .find(|p| p.is_file())
                    .with_context(|| format!("missing overlay dependency {d}"))?;
                cmd.arg("--extern").arg(format!("{}={}", p.extern_name(dep), path.display()));
            }
            self.attach_helpers(&mut cmd, id, p, src)?;
            if test {
                self.with_tests(&mut cmd, p)?;
            }
            Ok(cmd)
        }
    }

    /// Snapshot unused imports before and after elaborating an
    /// associated record in a consumer. Only the latter sees the
    /// provider's generated record and its checked Rust impl.
    pub(crate) fn record_imports(
        &self,
        id: &str,
        p: &Package,
        src: &Path,
        test: bool,
        translated: bool,
    ) -> Result<Vec<serde_json::Value>> {
        let mut c = Command::new("rustc");
        c.env("RUSTC_BOOTSTRAP", "1");
        let c = if translated {
            let stage = self.dir.path().join("records");
            let mut overlay = self.overlay(&stage, id, p, src, None)(c, test)?;
            if src.parent().context("missing record stage")?.join(crate::forward::MANIFEST).try_exists()? {
                self.support(&mut overlay);
            }
            overlay
        } else {
            self.staged_command(id, p, src, test, c)?
        };
        self.unused_spans(c)
    }
    pub fn check_overlay(
        &self,
        layer: Layer,
        id: &str,
        p: &Package,
        src: &Path,
        scope: &crate::test_scope::TestScope,
    ) -> Result<Vec<String>> {
        // Subsequent clients must see a complete pre-rewrite layer.
        // Mixing a reference rlib with another compilation's rmeta for
        // one of its dependencies can collide on StableCrateId.
        self.original_metadata(id, p)?;
        let label = match layer {
            Layer::Combined => "boolean",
            Layer::Scalars => "scalars",
            Layer::Arrays => "arrays",
            Layer::Packed => "packed",
            Layer::SliceOutput => "slice_output",
            Layer::Records => "records",
            Layer::ByteStrings => "byte_strings",
            _ => anyhow::bail!("unexpected final overlay"),
        };
        let stage = self.dir.path().join(label);
        std::fs::create_dir_all(&stage)?;
        let package = src.parent().context("missing source stage")?;
        let composed = package.join("dispatch.json").try_exists()?;
        let support = package.join(crate::forward::MANIFEST).try_exists()?;
        let build = self.overlay(&stage, id, p, src, None);
        let mut results = Vec::new();
        for test in [false, true] {
            if composed && (!test || scope.missing.is_empty()) {
                let mut probe = build(self.concrete_driver()?, test)?;
                if support {
                    self.support(&mut probe);
                }
                results.push(checked(&mut probe).with_context(|| format!("checking {label} dispatch"))?);
            }
            let mut cmd = build(Command::new("rustc"), test)?;
            if support {
                self.support(&mut cmd);
            }
            let output = if test { stage.join("checked.rmeta") } else { stage.join(format!("lib{id}.rmeta")) };
            let result =
                checked(cmd.env("RUSTC_BOOTSTRAP", "1").arg("--emit=metadata").arg("-o").arg(output)).map(|_| ());
            if test {
                scope.recheck(p, result)?;
            } else {
                result.with_context(|| format!("checking {label} translation with Rust"))?;
            }
        }
        Ok(results)
    }

    /// Check the Rust form of the transformed graph. Keep those metadata
    /// files out of all compiler queries about the original sources.
    pub fn before_forward(
        &self,
        id: &str,
        p: &Package,
        src: &Path,
        scope: &crate::test_scope::TestScope,
    ) -> Result<Vec<String>> {
        self.original_metadata(id, p)?;
        let command = self.overlay(self.dir.path(), id, p, src, None);
        let mut results = Vec::new();
        for test in [false, true] {
            if !test || scope.missing.is_empty() {
                let mut probe = command(self.concrete_driver()?, test)?;
                results.push(checked(&mut probe).context("collecting original concrete dispatch")?);
            }
        }
        Ok(results)
    }

    pub fn check_forward(
        &self,
        id: &str,
        p: &Package,
        src: &Path,
        scope: &crate::test_scope::TestScope,
        needs_support: bool,
    ) -> Result<Vec<String>> {
        use crate::forward::NAME;
        self.original_metadata(id, p)?;
        let tmp = self.dir.path();
        let stage = tmp.join("forward");
        std::fs::create_dir_all(&stage)?;
        let helper = stage.join(format!("lib{NAME}.rmeta"));
        if needs_support && !helper.try_exists()? {
            ensure!(!self.graph.keys().any(|n| ident(n) == NAME), "generated library name {NAME} already in use");
            let source = stage.join(format!("{NAME}.rs"));
            std::fs::write(&source, crate::forward::support(true))?;
            Self::dispatch_metadata(
                Command::new("rustc")
                    .args(["--crate-name", NAME, "--edition=2024", "--target", TARGET, "--crate-type=lib"])
                    .arg("-Cdebug-assertions=no")
                    .arg(&source),
                &helper,
            )?;
        }
        let command = |mut cmd: Command, test| {
            if needs_support {
                self.support(&mut cmd);
            }
            self.overlay(&stage, id, p, src, None)(cmd, test)
        };
        let mut results = Vec::new();
        for test in [false, true] {
            if test && !scope.missing.is_empty() {
                let mut check = command(Command::new("rustc"), true)?;
                check.env("RUSTC_BOOTSTRAP", "1").args(["--emit=metadata", "-o"]).arg(tmp.join("missing.rmeta"));
                scope.recheck(p, checked(&mut check).map(|_| ()))?;
                continue;
            }
            let probe = self.concrete_driver()?;
            let mut probe = command(probe, test)?;
            results.push(checked(&mut probe).context("collecting concrete dispatch")?);
            let mut cmd = command(Command::new("rustc"), test)?;
            cmd.env("RUSTC_BOOTSTRAP", "1").arg("--emit=metadata");
            let output = if test { stage.join("checked.rmeta") } else { stage.join(format!("lib{id}.rmeta")) };
            checked(cmd.arg("-o").arg(output)).context("checking rewritten method dispatch with Rust")?;
        }
        Ok(results)
    }

    // Check macro payloads in the same Cargo unit. The source path must
    // stay fixed between the two expansions (file! and module lookup).
    pub fn expanded(&self, id: &str, p: &Package, src: &Path) -> Result<String> {
        self.expansion(id, p, src, p.test, false)
    }

    pub fn relocated_expansion(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        self.expansion(id, p, src, test, true)
    }

    pub(crate) fn expansion(&self, id: &str, p: &Package, src: &Path, test: bool, remap: bool) -> Result<String> {
        let mut cmd = Command::new("rustc");
        self.configure_mode(&mut cmd, id, p, src, test)?;
        if remap {
            cmd.arg(format!("--remap-path-prefix={}=/crate", src.to_str().context("invalid crate root")?));
        }
        checked(cmd.env("RUSTC_BOOTSTRAP", "1").arg("-Zunpretty=expanded"))
    }

    pub fn mir(&self, id: &str, p: &Package, src: &Path) -> Result<String> {
        self.mir_mode(id, p, src, p.test)
    }

    pub fn mir_mode(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let mut cmd = Command::new("rustc");
        self.configure_mode(&mut cmd, id, p, src, test)?;
        checked(cmd.env("RUSTC_BOOTSTRAP", "1").arg("-Zunpretty=mir"))
    }

    pub fn qualified_mir(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        self.qualified_mir_with_scope(id, p, src, test, "diagnostics")
    }

    // Rust places the absolute path of each test in TestDesc, including
    // its allocation bytes. Only for the published digest, after comparing
    // the original and rewritten programs byte for byte, have rustc name
    // those paths consistently. Never edit the MIR or its constants.
    pub fn mir_digest(&self, id: &str, p: &Package, src: &Path, test: bool, compared: &str) -> Result<String> {
        Self::digest_with_remap(test, compared, |scope| self.qualified_mir_with_scope(id, p, src, test, scope))
    }

    // The remapped query must use the same dependencies as the comparison.
    // In particular, a generated test can import an override shim that the
    // original Cargo metadata has never declared.
    fn digest_with_remap(test: bool, compared: &str, remap: impl FnOnce(&str) -> Result<String>) -> Result<String> {
        if test && compared.contains("test::types::TestDesc {") {
            let stable = remap("diagnostics,macro")?;
            return Ok(crate::reports::digest_bytes(stable.as_bytes()));
        }
        Ok(crate::reports::digest_bytes(compared.as_bytes()))
    }

    fn qualified_mir_with_scope(&self, id: &str, p: &Package, src: &Path, test: bool, scope: &str) -> Result<String> {
        let mut cmd = self.qualified_command(src, scope)?;
        self.configure_mode(&mut cmd, id, p, src, test)?;
        checked(&mut cmd)
    }

    // A block containing only an empty statement creates a unit
    // temporary at level zero. Level one removes it. Compare at the
    // actual source path before using stable test harness names.
    pub(crate) fn statement_mir(&self, id: &str, p: &Package, src: &Path, test: bool, report: bool) -> Result<String> {
        let scope = if report { "diagnostics,macro" } else { "diagnostics" };
        let mut cmd = self.qualified_level(src, scope, 1)?;
        self.configure_mode(&mut cmd, id, p, src, test)?;
        checked(&mut cmd)
    }

    fn qualified_command(&self, src: &Path, scope: &str) -> Result<Command> {
        self.qualified_level(src, scope, 0)
    }

    pub fn ref_flow(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let cmd = self.mir_command(src, "diagnostics", 0, "--bald-ref-flow")?;
        let out = checked(&mut self.staged_command(id, p, src, test, cmd)?)?;
        Ok(out.strip_suffix("ref-flow-complete\n").context("incomplete reference flow checks")?.to_owned())
    }

    pub fn ref_delegates(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let command = self.mir_command(src, "diagnostics", 0, "--bald-ref-delegates")?;
        checked(&mut self.staged_command(id, p, src, test, command)?)
    }

    pub fn staged_mir(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        self.staged_mir_with_scope(id, p, src, test, "diagnostics")
    }

    fn staged_mir_with_scope(&self, id: &str, p: &Package, src: &Path, test: bool, scope: &str) -> Result<String> {
        let cmd = self.qualified_command(src, scope)?;
        checked(&mut self.staged_command(id, p, src, test, cmd)?)
    }

    // A target-known feature can expand to a short circuit rather than a
    // literal. Require rustc to eliminate that branch on the selected target.
    pub fn folded_mir(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let cmd = self.qualified_level(src, "diagnostics", 1)?;
        checked(&mut self.staged_command(id, p, src, test, cmd)?)
    }

    // A mutable UFCS argument inserts a reborrow at level zero. Let
    // rustc remove the temporary, keeping calls visible for comparison.
    pub fn dispatch_mir(&self, id: &str, p: &Package, src: &Path, test: bool, report: bool) -> Result<String> {
        let scope = if report { "diagnostics,macro" } else { "diagnostics" };
        let cmd = self.qualified_level(src, scope, 2)?;
        // An overlay supplies its own default for metadata. Set the
        // comparison level last on both direct and translated inputs.
        let mut cmd = self.staged_command(id, p, src, test, cmd)?;
        checked(cmd.args(["-Zmir-opt-level=2", "-Zinline-mir=no"]))
    }

    pub fn inlined_mir(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let cmd = self.qualified_level(src, "diagnostics", 3)?;
        checked(&mut self.staged_command(id, p, src, test, cmd)?)
    }

    fn qualified_level(&self, src: &Path, scope: &str, level: u8) -> Result<Command> {
        self.mir_command(src, scope, level, "--bald-qualified-mir")
    }

    pub fn module_mir(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let cmd = self.mir_command(src, "diagnostics", 0, "--bald-module-mir")?;
        checked(&mut self.staged_command(id, p, src, test, cmd)?)
    }

    // Dependency renaming runs after the Rust representation passes.
    // Audit against the same metadata for both spellings of the crate.
    pub fn alias_expansion(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let mut cmd = self.staged_command(id, p, src, test, Command::new("rustc"))?;
        checked(cmd.env("RUSTC_BOOTSTRAP", "1").arg("-Zunpretty=expanded"))
    }

    pub fn alias_bindings(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let cmd = self.mir_command(src, "diagnostics", 0, "--bald-aliases")?;
        checked(&mut self.staged_command(id, p, src, test, cmd)?)
    }

    pub fn staged_mir_digest(&self, id: &str, p: &Package, src: &Path, test: bool, compared: &str) -> Result<String> {
        Self::digest_with_remap(test, compared, |scope| self.staged_mir_with_scope(id, p, src, test, scope))
    }

    pub fn fingerprints(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let cmd = self.mir_command(src, "diagnostics", 0, "--bald-fingerprint")?;
        checked(&mut self.staged_command(id, p, src, test, cmd)?)
    }

    pub fn function_fingerprints(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let cmd = self.mir_command(src, "diagnostics", 0, "--bald-functions")?;
        checked(&mut self.staged_command(id, p, src, test, cmd)?)
    }

    pub fn body_fingerprints(
        &self,
        id: &str,
        p: &Package,
        src: &Path,
        test: bool,
        remap: bool,
        stage: (u8, &str),
    ) -> Result<String> {
        let (level, mode) = stage;
        let scope = if remap { "all" } else { "diagnostics" };
        let cmd = self.mir_command(src, scope, level, mode)?;
        let mut cmd = self.staged_command(id, p, src, test, cmd)?;
        checked(cmd.arg(format!("-Zmir-opt-level={level}")).arg("-Zinline-mir=no"))
    }

    pub fn executable_fingerprints(
        &self,
        id: &str,
        p: &Package,
        src: &Path,
        test: bool,
        remap: bool,
        rule: BodyRule,
    ) -> Result<String> {
        let scope = if remap { "all" } else { "diagnostics" };
        let mode = match rule {
            BodyRule::ByteSteps => "--bald-byte-steps",
            BodyRule::Closure => "--bald-closure-mir",
            BodyRule::OsCalls => "--bald-os-calls",
            BodyRule::Queries => "--bald-queries",
        };
        let cmd = self.mir_command(src, scope, 3, mode)?;
        // Keep optimization flags last even when an overlay set its own.
        let mut cmd = self.staged_command(id, p, src, test, cmd)?;
        if matches!(rule, BodyRule::ByteSteps) {
            // Compare after rustc has inlined the standard methods and
            // removed temporary lifetime markers, as in optimized codegen.
            return checked(cmd.args([
                "-Zmir-opt-level=3",
                "-Zinline-mir=yes",
                "-Zmir-enable-passes=+RemoveStorageMarkers",
            ]));
        }
        checked(cmd.args(["-Zmir-opt-level=3", "-Zinline-mir=no"]))
    }

    pub fn query_object(&self, id: &str, p: &Package, src: &Path) -> Result<Vec<u8>> {
        let path = src.join("lookup.o");
        let mut cmd = self.staged_command(id, p, src, false, Command::new("rustc"))?;
        checked(cmd.args(["--emit=obj", "-Copt-level=3", "-Ccodegen-units=1", "-Cdebuginfo=0", "-o"]).arg(&path))?;
        Ok(std::fs::read(path)?)
    }

    // TestDesc::source_file contains the path of this particular staging
    // directory. Use rustc's own remap for the published digest only. The
    // unremapped comparison still checks file! and other path observations.
    pub fn report_fingerprints(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let cmd = self.mir_command(src, "all", 0, "--bald-fingerprint")?;
        checked(&mut self.staged_command(id, p, src, test, cmd)?)
    }

    pub fn local_impl(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let cmd = self.mir_command(src, "diagnostics", 0, "--bald-local-impl")?;
        checked(&mut self.staged_command(id, p, src, test, cmd)?)
    }

    fn mir_command(&self, src: &Path, scope: &str, level: u8, mode: &str) -> Result<Command> {
        let mut cmd = self.driver()?;
        // Identify closures by their definition path. Otherwise even a
        // type spelling change on the same line renames a closure in MIR.
        cmd.env("RUSTC_BOOTSTRAP", "1")
            .arg(mode)
            .arg(format!("-Zmir-opt-level={level}"))
            .args(["-Zspan-free-formats=yes", "--sysroot"])
            .arg(&self.sysroot)
            // rustc prints anonymous impl identities with the temporary
            // stage path even in span-free MIR. For equivalence change
            // only diagnostics. Paths observed by file! stay visible.
            .arg(format!("--remap-path-prefix={}=/bald-source", src.to_str().context("invalid MIR input path")?))
            .arg(format!("--remap-path-scope={scope}"));
        Ok(cmd)
    }

    fn driver(&self) -> Result<Command> {
        let driver = self.dir.path().join("resolve");
        if !driver.exists() {
            use std::{io::Write, os::unix::fs::OpenOptionsExt};
            let rustc = checked(Command::new("rustc").arg("-vV"))?;
            let mut cache = DRIVER.lock().map_err(|_| anyhow::anyhow!("building compiler adapter panicked"))?;
            let compiled = self.dir.path().join("compiled");
            if let Some(image) = cache.as_ref()
                && image.sysroot == self.sysroot
                && image.rustc == rustc
            {
                std::fs::OpenOptions::new()
                    .create_new(true)
                    .write(true)
                    .mode(0o700)
                    .open(&compiled)?
                    .write_all(&image.bytes)?;
                std::fs::rename(compiled, &driver)?;
                return Ok(Command::new(driver));
            }
            let lib = self.sysroot.join("lib");
            let source = self.dir.path().join("resolve.rs");
            std::fs::write(&source, INSPECT)?;
            for &(module, bytes) in MODULES {
                std::fs::write(self.dir.path().join(format!("{module}.rs")), bytes)?;
            }
            checked(
                Command::new("rustc")
                    .env("RUSTC_BOOTSTRAP", "1")
                    .args(["--edition=2024"])
                    .arg(source)
                    .arg("-L")
                    .arg(&lib)
                    .arg("-C")
                    .arg(format!("link-arg=-Wl,-rpath,{}", lib.display()))
                    .arg("-o")
                    .arg(&compiled),
            )
            .context("building compiler adapter (requires rustup component add rustc-dev)")?;
            *cache = Some(DriverImage { sysroot: self.sysroot.clone(), rustc, bytes: std::fs::read(&compiled)? });
            std::fs::rename(compiled, &driver)?;
        }
        Ok(Command::new(driver))
    }

    pub fn inputs(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<BTreeSet<String>> {
        self.inventory(id, p, src, test, "input\t")
    }

    pub fn staged_inputs(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<BTreeSet<String>> {
        let output = self.staged_inspect(id, p, src, test, "--bald-inputs")?;
        Self::parse_inventory(src, "input\t", &output)
    }

    pub fn reads(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<BTreeSet<String>> {
        self.inventory(id, p, src, test, "read\t")
    }

    fn inventory(&self, id: &str, p: &Package, src: &Path, test: bool, prefix: &str) -> Result<BTreeSet<String>> {
        let mut cmd = self.driver()?;
        cmd.arg("--bald-inputs").arg("--sysroot").arg(&self.sysroot);
        self.configure_mode(&mut cmd, id, p, src, test)?;
        let output = checked(&mut cmd)?;
        Self::parse_inventory(src, prefix, &output)
    }

    fn parse_inventory(src: &Path, prefix: &str, output: &str) -> Result<BTreeSet<String>> {
        let files = output.lines().filter_map(|s| s.strip_prefix(prefix).map(String::from)).collect::<BTreeSet<_>>();
        let root = src.join("lib.rs").canonicalize()?;
        ensure!(
            files.contains(&format!("{root:?}")) && output.lines().any(|s| s == "inputs-complete"),
            "incomplete compiler file inventory"
        );
        Ok(files)
    }

    pub fn strings(&self, id: &str, p: &Package, src: &Path, test: bool, selected: &[String]) -> Result<String> {
        let mut cmd = self.driver()?;
        cmd.arg("--bald-strings").arg(selected.join("\n")).arg("--sysroot").arg(&self.sysroot);
        self.configure_mode(&mut cmd, id, p, src, test)?;
        checked(&mut cmd)
    }

    pub fn inspect(&self, id: &str, p: &Package, src: &Path) -> Result<String> {
        self.inspect_mode(id, p, src, p.test)
    }
    pub fn location_inputs(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        self.staged_inspect(id, p, src, test, "--bald-location-inputs")
    }

    pub fn forward(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        self.staged_inspect(id, p, src, test, "--bald-forward")
    }
    pub fn vec_mut(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        self.staged_inspect(id, p, src, test, "--bald-vec-mut")
    }

    fn concrete_driver(&self) -> Result<Command> {
        let mut c = self.driver()?;
        c.env("RUSTC_BOOTSTRAP", "1").args(["--bald-concrete", "--sysroot"]).arg(&self.sysroot);
        Ok(c)
    }
    fn client_dependencies(&self, cmd: &mut Command, id: &str) -> Result<()> {
        if self.any_macros {
            let mut matches = self.graph.iter().filter(|(key, _)| ident(key) == id);
            let (_, p) = matches.next().context("unknown Rust client dependency")?;
            ensure!(matches.next().is_none(), "ambiguous Rust client dependency");
            self.host_tools(cmd, p, false)?;
        }
        Ok(())
    }

    fn client_overlay(&self, mut cmd: Command, stage: &Path, externs: &[String], search: &str) -> Result<Command> {
        let layers = self.layers(stage);
        cmd.env("RUSTC_BOOTSTRAP", "1").args([
            "--edition=2024",
            "--target",
            TARGET,
            "--crate-name",
            "driver_compare",
            "-O",
            "-Zmir-opt-level=0",
        ]);
        for folder in &layers {
            cmd.arg("-L").arg(format!("dependency={}", folder.display()));
        }
        cmd.arg("-L").arg(search);
        for arg in externs {
            let id = arg.split_once('=').context("invalid compiler dependency")?.0;
            self.client_dependencies(&mut cmd, id)?;
            let name = format!("lib{id}.rmeta");
            let meta = layers.iter().map(|d| d.join(&name)).find(|m| m.is_file());
            cmd.arg("--extern");
            if let Some(path) = meta {
                cmd.arg(format!("{id}={}", path.display()));
            } else {
                cmd.arg(arg);
            }
        }
        Ok(cmd)
    }

    pub fn concrete_client(&self, layer: Layer, externs: &[String], search: &str, client: &Path) -> Result<String> {
        let tmp = self.dir.path();
        let stage = match layer {
            Layer::Original => tmp.to_owned(),
            Layer::Forwarded => tmp.join("forward"),
            Layer::Combined => tmp.join("boolean"),
            Layer::Scalars => tmp.join("scalars"),
            Layer::Arrays => tmp.join("arrays"),
            Layer::Packed => tmp.join("packed"),
            Layer::SliceOutput => tmp.join("slice_output"),
            Layer::Records => tmp.join("records"),
            Layer::ByteStrings => tmp.join("byte_strings"),
        };
        let mut c = self.client_overlay(self.concrete_driver()?, &stage, externs, search)?;
        checked(c.arg("--cap-lints=allow").arg(client))
    }

    // A saved manifest is not the compiler metadata for that stage.
    // Require a replay before letting a standalone comparison use it.
    pub fn client_evidence(&self, id: &str, manifest: &Path) -> Result<()> {
        let dir = self.dir.path();
        let name = format!("lib{id}.rmeta");
        for (file, layer, label) in [
            ("dispatch.json", "forward", "concrete dispatch"),
            ("boolean.json", "boolean", "boolean"),
            (crate::scalar_values::MANIFEST, "scalars", "recursive integer constants"),
            (crate::array_projection::MANIFEST, "arrays", "array projections"),
            ("packed.json", "packed", "packed"),
            ("slice_output.json", "slice_output", "slice output"),
            ("records.json", "records", "associated record"),
            ("byte_strings.json", "byte_strings", "byte string"),
        ] {
            if manifest.with_file_name(file).try_exists()? {
                ensure!(
                    dir.join(&name).is_file() && dir.join(layer).join(&name).is_file(),
                    "no {label} metadata for {id}"
                );
            }
        }
        Ok(())
    }

    fn record_client_command(
        &self,
        cmd: Command,
        externs: &[String],
        search: &str,
        path: &Path,
        after: bool,
    ) -> Result<Command> {
        let stage = self.dir.path().join(if after { "records" } else { "slice_output" });
        let mut cmd = self.client_overlay(cmd, &stage, externs, search)?;
        cmd.arg(path);
        Ok(cmd)
    }

    pub(crate) fn record_client(&self, externs: &[String], search: &str, path: &Path, after: bool) -> Result<String> {
        let mut probe = self.driver()?;
        probe.args(["--bald-discover", "--sysroot"]).arg(&self.sysroot);
        checked(&mut self.record_client_command(probe, externs, search, path, after)?)
    }

    pub(crate) fn record_client_imports(
        &self,
        externs: &[String],
        search: &str,
        path: &Path,
        after: bool,
    ) -> Result<Vec<serde_json::Value>> {
        self.unused_spans(self.record_client_command(Command::new("rustc"), externs, search, path, after)?)
    }

    pub fn client_storage(&self, externs: &[String], search: &str, path: &Path) -> Result<String> {
        self.client_inspect(&["--bald-storage"], externs, search, path)
    }
    pub fn client_boolean(&self, externs: &[String], search: &str, path: &Path, after: bool) -> Result<String> {
        let stage = self.dir.path().join(if after { "boolean" } else { "forward" });
        let mut probe = self.driver()?;
        probe.args(["--bald-discover", "--cap-lints=allow", "--sysroot"]).arg(&self.sysroot);
        let mut c = self.client_overlay(probe, &stage, externs, search)?;
        checked(c.arg(path))
    }
    pub fn check_boolean_client(&self, externs: &[String], search: &str, path: &Path) -> Result<()> {
        let stage = self.dir.path().join("boolean");
        let mut cmd = self.client_overlay(Command::new("rustc"), &stage, externs, search)?;
        checked(cmd.arg("--emit=metadata").arg(path).arg("-o").arg(stage.join("checked.rmeta")))?;
        Ok(())
    }

    pub fn client_packed(&self, externs: &[String], search: &str, path: &Path) -> Result<String> {
        let mut probe = self.driver()?;
        probe.args(["--bald-packed", "--cap-lints=allow", "--sysroot"]).arg(&self.sysroot);
        let mut cmd = self.client_overlay(probe, &self.dir.path().join("boolean"), externs, search)?;
        checked(cmd.arg(path))
    }

    pub fn check_packed_client(&self, externs: &[String], search: &str, path: &Path) -> Result<()> {
        let stage = self.dir.path().join("packed");
        let mut cmd = self.client_overlay(Command::new("rustc"), &stage, externs, search)?;
        checked(cmd.arg("--emit=metadata").arg(path).arg("-o").arg(stage.join("checked.rmeta")))?;
        Ok(())
    }

    fn client_inspect(&self, options: &[&str], externs: &[String], search: &str, path: &Path) -> Result<String> {
        let mut cmd = self.driver()?;
        cmd.args(options).arg("--sysroot").arg(&self.sysroot).args([
            "--target",
            TARGET,
            "--edition=2024",
            "--crate-name",
            "driver_compare",
            "-O",
            "--cap-lints=allow",
            "-L",
            search,
        ]);
        for arg in externs {
            self.client_dependencies(&mut cmd, arg.split_once('=').context("invalid compiler dependency")?.0)?;
            cmd.arg("--extern").arg(arg);
        }
        checked(cmd.arg(path))
    }

    pub fn forward_client(&self, externs: &[String], search: &str, path: &Path) -> Result<String> {
        self.client_inspect(&["--bald-forward"], externs, search, path)
    }

    pub fn check_selector_client(&self, externs: &[String], search: &str, path: &Path) -> Result<()> {
        let records = self.client_inspect(&["--bald-discover"], externs, search, path)?;
        ensure!(
            !crate::range_index::candidate(&records),
            "direct client calls or definitions of a custom Index trait require review"
        );
        Ok(())
    }

    pub fn inspect_pairs(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        self.inspect_with(id, p, src, test, &["--bald-pairs"])
    }

    pub fn inspect_mode(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        self.inspect_with(id, p, src, test, &[])
    }

    pub(crate) fn c_string_views(&self, id: &str, p: &Package, src: &Path, test: bool, after: bool) -> Result<String> {
        self.inspect_with(id, p, src, test, &["--bald-c-string-views", if after { "true" } else { "false" }])
    }

    pub(crate) fn whole_receiver(
        &self,
        id: &str,
        p: &Package,
        src: &Path,
        test: bool,
        names: &str,
        after: bool,
    ) -> Result<String> {
        self.inspect_with(id, p, src, test, &["--bald-whole-receiver", names, if after { "true" } else { "false" }])
    }

    pub(crate) fn cfg_selection(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        self.inspect_with(id, p, src, test, &["--bald-cfg-select"])
    }

    pub(crate) fn root_selectors(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        self.inspect_with(id, p, src, test, &["--bald-root-selectors"])
    }

    pub(crate) fn cpu_dependency(&self, name: &str) -> Result<&Package> {
        self.graph.get(name).context("unknown native module dependency")
    }

    pub(crate) fn cpu_module(&self, id: &str, p: &Package, src: &Path, test: bool, owner: &str) -> Result<String> {
        let cmd = self.mir_command(src, "diagnostics", 0, &format!("--bald-cpu-module={owner}"))?;
        checked(&mut self.staged_command(id, p, src, test, cmd)?)
    }

    // A native module is built separately by rules_rust. Resolve the exact
    // staged sources in isolation, without the translator's search paths,
    // proc macros, test metadata, crate environment or helper overlays.
    pub(crate) fn cpu_native(
        &self,
        id: &str,
        p: &Package,
        src: &Path,
        owner: &str,
        dependency: Option<(&str, &Path)>,
        output: Option<&Path>,
    ) -> Result<String> {
        let mut cmd = if output.is_some() {
            Command::new("rustc")
        } else {
            self.mir_command(src, "diagnostics", 0, &format!("--bald-cpu-module={owner}"))?
        };
        let mut config = p.clone();
        config.cargo_env.clear();
        ensure!(config.script.is_none(), "native module depends on build script output");
        configure_cargo(&mut cmd, &config);
        cmd.args([
            if dependency.is_some() { "-Dunused-crate-dependencies" } else { "--cap-lints=allow" },
            "--edition",
            &p.edition,
            "--target",
            TARGET,
            "--crate-name",
            id,
            "--crate-type=lib",
        ])
        .arg(src.join("lib.rs"));
        if let Some((name, path)) = dependency {
            cmd.arg("--extern").arg(format!("{name}={}", path.display()));
        }
        if let Some(file) = output {
            cmd.arg("--emit=metadata").arg("-o").arg(file);
        }
        checked(&mut cmd)
    }

    pub fn identity_provider(&self, name: &str) -> Result<&Package> {
        self.graph.get(name).context("unknown type identity provider")
    }

    pub fn identities(&self, id: &str, p: &Package, src: &Path, test: bool, imports: &str) -> Result<String> {
        self.inspect_with(id, p, src, test, &["--bald-identity", &format!("--bald-inputs={imports}")])
    }

    pub fn storage(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        self.inspect_with(id, p, src, test, &["--bald-storage"])
    }

    pub fn imports(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        self.staged_inspect(id, p, src, test, "--bald-imports")
    }

    pub fn packed(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        self.staged_inspect(id, p, src, test, "--bald-packed")
    }

    pub(crate) fn test_checks(&self, id: &str, p: &Package, src: &Path) -> Result<String> {
        self.staged_inspect(id, p, src, true, "--bald-test-checks")
    }

    pub(crate) fn named_view(&self, id: &str, p: &Package, src: &Path, test: bool, target: &str) -> Result<String> {
        let mut probe = self.driver()?;
        probe.args(["--bald-named-view", target, "--sysroot"]).arg(&self.sysroot);
        checked(&mut self.staged_command(id, p, src, test, probe)?)
    }

    pub fn borrowed(&self, id: &str, p: &Package, src: &Path, test: bool, target: &str) -> Result<String> {
        let mut probe = self.driver()?;
        probe.args(["--bald-borrowed", target, "--sysroot"]).arg(&self.sysroot);
        checked(&mut self.staged_command(id, p, src, test, probe)?)
    }

    pub(crate) fn byte_string_client(&self, externs: &[String], search: &str, path: &Path) -> Result<String> {
        let mut probe = self.driver()?;
        probe.args(["--bald-byte-strings", "client", "--sysroot"]).arg(&self.sysroot);
        checked(&mut self.record_client_command(probe, externs, search, path, true)?)
    }

    pub fn byte_strings(&self, id: &str, p: &Package, src: &Path, test: bool, target: &str) -> Result<String> {
        let mut probe = self.driver()?;
        probe.args(["--bald-byte-strings", target, "--sysroot"]).arg(&self.sysroot);
        checked(&mut self.staged_command(id, p, src, test, probe)?)
    }

    pub(crate) fn byte_unused(
        &self,
        id: &str,
        p: &Package,
        src: &Path,
        test: bool,
        projected: bool,
    ) -> Result<Vec<serde_json::Value>> {
        let mut cmd = Command::new("rustc");
        cmd.env("RUSTC_BOOTSTRAP", "1");
        if projected {
            cmd = self.overlay(&self.dir.path().join("byte_strings"), id, p, src, None)(cmd, test)?;
            if src.parent().context("missing byte stage")?.join(crate::forward::MANIFEST).try_exists()? {
                self.support(&mut cmd);
            }
        } else {
            cmd = self.staged_command(id, p, src, test, cmd)?;
        }
        self.unused_diagnostics(cmd)
    }

    pub(crate) fn byte_test_helpers(
        &self,
        id: &str,
        p: &Package,
        src: &Path,
        mut rewrite: impl FnMut(&Path, &std::collections::BTreeMap<String, String>, &str) -> Result<Vec<serde_json::Value>>,
    ) -> Result<std::collections::BTreeMap<String, serde_json::Value>> {
        let tests = self.replay.unwrap_or(&self.tests).borrow();
        let Some(inputs) = tests.get(&p.src) else { return Ok(Default::default()) };
        inputs.verify(p)?;
        self.original_metadata(id, p)?;
        let dir = self.dir.path();
        let client = self.overlay(&dir.join("records"), id, p, src, None)(Command::new("rustc"), false)?;
        let probe = || {
            let mut cmd = self.driver()?;
            cmd.args(["--bald-byte-strings", "client", "--sysroot"]).arg(&self.sysroot);
            Ok(cmd)
        };
        inputs.project_helpers(&dir.join("byte_strings"), &client, probe, |helper, imports, mut cmd| {
            rewrite(helper, imports, &checked(&mut cmd)?)
        })
    }

    pub fn slice_owner(&self, id: &str, p: &Package, src: &Path, test: bool, target: &str) -> Result<String> {
        let mut probe = self.driver()?;
        probe.args(["--bald-slice-owner", target, "--sysroot"]).arg(&self.sysroot);
        checked(&mut self.staged_command(id, p, src, test, probe)?)
    }

    pub fn scalar_reader(
        &self,
        externs: &[String],
        search: &str,
        path: &Path,
        targets: &str,
        translated: bool,
    ) -> Result<String> {
        let mut probe = self.driver()?;
        probe.args(["--bald-scalar-clients", targets, "--sysroot"]).arg(&self.sysroot);
        let stage = self.dir.path().join(if translated { "scalars" } else { "boolean" });
        let mut c = self.client_overlay(probe, &stage, externs, search)?;
        checked(c.arg("--cap-lints=allow").arg(path))
    }
    pub fn scalar_reader_unused(
        &self,
        externs: &[String],
        search: &str,
        path: &Path,
    ) -> Result<Vec<serde_json::Value>> {
        let mut c = self.client_overlay(Command::new("rustc"), &self.dir.path().join("scalars"), externs, search)?;
        c.arg(path);
        self.unused_diagnostics(c)
    }
    pub fn scalar_unused(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<Vec<serde_json::Value>> {
        let stage = self.dir.path().join("scalars");
        let mut c = self.overlay(&stage, id, p, src, None)(Command::new("rustc"), test)?;
        c.env("RUSTC_BOOTSTRAP", "1");
        if src.parent().context("missing integer stage")?.join(crate::forward::MANIFEST).try_exists()? {
            self.support(&mut c);
        }
        self.unused_diagnostics(c)
    }

    pub fn scalar_clients(
        &self,
        id: &str,
        p: &Package,
        src: &Path,
        test: bool,
        targets: &str,
        translated: bool,
    ) -> Result<String> {
        let mut probe = self.driver()?;
        probe.env("RUSTC_BOOTSTRAP", "1").args(["--bald-scalar-clients", targets, "--sysroot"]).arg(&self.sysroot);
        if !translated {
            return checked(&mut self.staged_command(id, p, src, test, probe)?);
        }
        let stage = self.dir.path().join("scalars");
        let mut probe = self.overlay(&stage, id, p, src, None)(probe, test)?;
        if src.parent().context("missing integer stage")?.join(crate::forward::MANIFEST).try_exists()? {
            self.support(&mut probe);
        }
        checked(&mut probe)
    }

    pub fn integer_defaults(&self, id: &str, p: &Package, src: &Path, test: bool, targets: &str) -> Result<String> {
        let mut probe = self.driver()?;
        probe.args(["--bald-integer-defaults", targets, "--sysroot"]).arg(&self.sysroot);
        checked(&mut self.staged_command(id, p, src, test, probe)?)
    }

    pub fn overlap(&self, id: &str, p: &Package, src: &Path, test: bool, roots: &str, records: &str) -> Result<String> {
        let mut probe = self.driver()?;
        probe.args(["--bald-overlap", roots, records, "--sysroot"]).arg(&self.sysroot);
        checked(&mut self.staged_command(id, p, src, test, probe)?)
    }

    fn slice_probe(&self, src: &Path) -> Result<Command> {
        let mut cmd = self.driver()?;
        cmd.env("RUSTC_BOOTSTRAP", "1")
            .args(["--bald-slice-output", "--cap-lints=allow", "-Zspan-free-formats=yes", "--sysroot"])
            .arg(&self.sysroot)
            .arg(format!("--remap-path-prefix={}=/bald-source", src.to_str().context("invalid source path")?))
            .arg("--remap-path-scope=diagnostics");
        Ok(cmd)
    }

    pub fn slice_output(&self, id: &str, p: &Package, src: &Path, test: bool, after: bool) -> Result<String> {
        self.original_metadata(id, p)?;
        let stage = self.dir.path().join(if after { "slice_output" } else { "packed" });
        let mut cmd = self.overlay(&stage, id, p, src, None)(self.slice_probe(src)?, test)?;
        if src.parent().context("missing package")?.join(crate::forward::MANIFEST).try_exists()? {
            self.support(&mut cmd);
        }
        checked(&mut cmd)
    }

    pub fn client_slice_output(&self, externs: &[String], search: &str, src: &Path, after: bool) -> Result<String> {
        let stage = self.dir.path().join(if after { "slice_output" } else { "packed" });
        let mut cmd = self.client_overlay(self.slice_probe(src)?, &stage, externs, search)?;
        checked(cmd.arg(src.join("main.rs")))
    }

    fn staged_inspect(&self, id: &str, p: &Package, src: &Path, test: bool, option: &str) -> Result<String> {
        let mut probe = self.driver()?;
        probe.args([option, "--sysroot"]).arg(&self.sysroot);
        checked(&mut self.staged_command(id, p, src, test, probe)?)
    }

    fn staged_command(&self, id: &str, p: &Package, src: &Path, test: bool, probe: Command) -> Result<Command> {
        self.staged_supplier(id, p, src, test, probe, None)
    }

    // Variadic checks replace exactly one direct dependency. Keep every
    // other import in the same layer that approved the caller, including
    // transitive method forwarding and its Rust support library.
    fn staged_supplier(
        &self,
        id: &str,
        p: &Package,
        src: &Path,
        test: bool,
        mut probe: Command,
        binding: Option<(&str, &Path)>,
    ) -> Result<Command> {
        if let Some((name, _)) = binding {
            ensure!(p.deps.contains(name), "C declaration supplier is not a direct dependency");
        }
        // References to newly generated Rust declarations must be resolved
        // against the same complete overlay that accepted their callers.
        if src != p.src {
            let package = src.parent().context("missing package for import audit")?;
            for (file, mode) in [
                ("byte_strings.json", "byte_strings"),
                ("records.json", "records"),
                ("slice_output.json", "slice_output"),
                ("packed.json", "packed"),
                (crate::array_projection::MANIFEST, "arrays"),
                (crate::scalar_values::MANIFEST, "scalars"),
                ("boolean.json", "boolean"),
                ("dispatch.json", "forward"),
            ] {
                if !package.join(file).try_exists()? {
                    continue;
                }
                let stage = self.dir.path().join(mode);
                ensure!(stage.join(format!("lib{id}.rmeta")).is_file(), "missing {mode} metadata for {id}");
                probe.env("RUSTC_BOOTSTRAP", "1");
                if package.join(crate::forward::MANIFEST).try_exists()? {
                    self.support(&mut probe);
                }
                return self.overlay(&stage, id, p, src, binding)(probe, test);
            }
        }
        if binding.is_some() {
            // Keep the full lint policy on a binding trial. A distinct
            // dev provider must not displace the selected trial metadata.
            self.configure_supplier(&mut probe, id, p, src, binding)?;
            if test {
                self.with_tests(&mut probe, p)?;
            }
        } else {
            self.configure_mode(&mut probe, id, p, src, test)?;
        }
        Ok(probe)
    }

    // The selected method may be implemented in a direct dependency.
    // Check that we can reproduce its limited use of Result in both
    // the source graph and the actual translated dependency.
    pub fn command_adapters(&self, package: &str, staged: &Path) -> Result<[String; 2]> {
        let p = self.graph.get(package).context("missing command error adapter provider")?;
        let id = ident(package);
        let control = crate::identity::rust_control(staged, &id, p, self)?;
        let src = control.as_ref().map(|dir| dir.path().join("src"));
        Ok([
            self.discover_mode(&id, p, &p.src, false)?,
            self.discover_mode(&id, p, src.as_deref().unwrap_or(staged), false)?,
        ])
    }

    pub fn discover(&self, id: &str, p: &Package, src: &Path) -> Result<String> {
        self.discover_mode(id, p, src, p.test)
    }

    pub fn discover_mode(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        self.staged_inspect(id, p, src, test, "--bald-discover")
    }

    pub fn optimized_collection(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let mut cmd = self.driver()?;
        cmd.env("RUSTC_BOOTSTRAP", "1").args(["--bald-discover", "--sysroot"]).arg(&self.sysroot);
        let mut cmd = self.staged_command(id, p, src, test, cmd)?;
        checked(cmd.args(["-Copt-level=3", "-Zinline-mir=yes", "-Zmir-opt-level=2"]))
    }

    pub fn bulk_blocks(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let text = self.staged_inspect(id, p, src, test, "--bald-bulk-blocks")?;
        Ok(text.strip_suffix("bulk-complete\n").context("incomplete macro block capture")?.to_owned())
    }

    pub fn volatile(&self, id: &str, p: &Package, src: &Path, test: bool, provider: &str) -> Result<String> {
        let mut cmd = self.driver()?;
        cmd.env("RUSTC_BOOTSTRAP", "1").args(["--bald-volatile", provider, "--sysroot"]).arg(&self.sysroot);
        let output = checked(&mut self.staged_command(id, p, src, test, cmd)?)?;
        Ok(output.strip_suffix("volatile-complete\n").context("incomplete volatile capture")?.to_owned())
    }
    pub fn widths(&self, id: &str, p: &Package, test: bool) -> Result<String> {
        let mut cmd = self.driver()?;
        cmd.env("RUSTC_BOOTSTRAP", "1").args(["--bald-widths", "--sysroot"]).arg(&self.sysroot);
        self.configure_mode(&mut cmd, id, p, &p.src, test)?;
        let output = checked(&mut cmd)?;
        Ok(output.strip_suffix("widths-complete\n").context("incomplete constant argument capture")?.to_owned())
    }

    // Use the actual application closure twice: first with its original
    // Rust sources, then with the client-specific predecessor witnesses.
    pub fn width_client(&self, order: &[String], client: &Path) -> Result<(String, String)> {
        let configure = |mut cmd: Command| -> Result<Command> {
            cmd.env("RUSTC_BOOTSTRAP", "1")
                .args([
                    "--target",
                    TARGET,
                    "--edition=2024",
                    "--crate-name",
                    "driver_compare",
                    "-O",
                    "--cap-lints=allow",
                ])
                .arg("-L")
                .arg(format!("dependency={}", self.dir.path().display()));
            for name in order {
                let id = ident(name);
                let pkg = &self.graph[name];
                let meta = self.original_metadata(&id, pkg)?;
                self.host_tools(&mut cmd, pkg, false)?;
                cmd.arg("--extern").arg(format!("{id}={}", meta.display()));
            }
            cmd.arg(client);
            Ok(cmd)
        };
        let mut probe = self.driver()?;
        probe.args(["--bald-widths", "--sysroot"]).arg(&self.sysroot);
        let rows = checked(&mut configure(probe)?)?;
        let observations = rows.strip_suffix("widths-complete\n").context("incomplete client widths")?.to_owned();
        let mir = checked(&mut configure(
            self.qualified_command(client.parent().context("missing client folder")?, "diagnostics")?,
        )?)?;
        Ok((observations, mir))
    }

    pub fn slice_calls(
        &self,
        id: &str,
        p: &Package,
        src: &Path,
        test: bool,
        copies: &str,
        callers: &str,
    ) -> Result<String> {
        let mut cmd = self.driver()?;
        cmd.env("RUSTC_BOOTSTRAP", "1")
            .args(["--bald-slice-calls", copies, callers, "-Zmir-opt-level=0", "-Zspan-free-formats=yes", "--sysroot"])
            .arg(&self.sysroot);
        let output = checked(&mut self.staged_command(id, p, src, test, cmd)?)?;
        ensure!(output.lines().last() == Some("slice-calls-complete"), "failed to match specialized slice MIR");
        Ok(output)
    }

    pub fn check_defaults(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let mut cmd = self.driver()?;
        cmd.env("RUSTC_BOOTSTRAP", "1")
            .args(["--bald-defaults", "-Zmir-opt-level=0", "-Zspan-free-formats=yes", "--sysroot"])
            .arg(&self.sysroot);
        self.configure_mode(&mut cmd, id, p, src, test)?;
        checked(&mut cmd)
    }

    pub fn once_eq(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let mut cmd = self.driver()?;
        cmd.env("RUSTC_BOOTSTRAP", "1").args(["--bald-once-eq", "-O", "--sysroot"]).arg(&self.sysroot);
        self.configure_mode(&mut cmd, id, p, src, test)?;
        checked(&mut cmd)
    }

    // A support library may replace selected standard-library bindings.
    // Check the same edit with a Rust crate re-exporting their actual
    // definitions. This establishes source binding preservation only.
    pub fn check_facade<T>(
        &self,
        id: &str,
        p: &Package,
        src: &Path,
        facade: (&str, &str),
        rewrite: impl FnOnce() -> Result<T>,
    ) -> Result<T> {
        self.check_facade_inputs(id, p, src, facade, None, rewrite)
    }

    pub fn check_facade_inputs<T>(
        &self,
        id: &str,
        p: &Package,
        src: &Path,
        (name, facade): (&str, &str),
        inputs: Option<&crate::test_scope::modules::Files>,
        rewrite: impl FnOnce() -> Result<T>,
    ) -> Result<T> {
        self.check_facade_steps(id, p, src, (name, facade), inputs, (None::<fn() -> Result<()>>, rewrite))
    }

    pub fn check_facade_steps<T>(
        &self,
        id: &str,
        p: &Package,
        src: &Path,
        (name, facade): (&str, &str),
        inputs: Option<&crate::test_scope::modules::Files>,
        (rename, rewrite): (Option<impl FnOnce() -> Result<()>>, impl FnOnce() -> Result<T>),
    ) -> Result<T> {
        ensure!(id != name && !self.graph.keys().any(|s| ident(s) == name), "{name} crate name conflict");
        let mut files = vec![];
        crate::specialize::files(src, &mut files)?;
        for file in files {
            ensure!(!std::fs::read_to_string(file)?.contains(name), "{name} helper name collision");
        }
        let folder = tempfile::tempdir_in(self.dir.path())?;
        let code = folder.path().join("lib.rs");
        let lib = folder.path().join(format!("lib{name}.rmeta"));
        std::fs::write(&code, facade)?;
        checked(
            Command::new("rustc")
                .args([
                    "--crate-name",
                    name,
                    "--edition=2024",
                    "--target",
                    TARGET,
                    "--crate-type=lib",
                    "--emit=metadata",
                ])
                .arg(&code)
                .arg("-o")
                .arg(&lib),
        )?;
        // Load the identical re-exports on both sides of the comparison.
        // Adapted callers use the last checked Rust dependency overlay.
        let inspect = |test, mode: &str| -> Result<String> {
            let mut cmd = self.driver()?;
            cmd.env("RUSTC_BOOTSTRAP", "1")
                .args([mode, "-Zmir-opt-level=0", "-Zspan-free-formats=yes", "--sysroot"])
                .arg(&self.sysroot);
            cmd.args(["-Zunstable-options", "--extern"]).arg(format!("force:{name}={}", lib.display()));
            checked(&mut self.staged_command(id, p, src, test, cmd)?)
        };
        // rustc includes the source spelling of impl Trait in a synthetic
        // parameter's name. Check just the re-export in that bound first,
        // by hashing typed bodies with the parameter index intact. The rest
        // of the edit must still agree on the entire qualified MIR dump.
        if let Some(rename) = rename {
            let typed = |test| -> Result<String> {
                let output = inspect(test, "--bald-identity-mir")?;
                ensure!(
                    output.lines().any(|row| row.starts_with("mir\t")) && output.lines().last() == Some("mir-complete"),
                    "incomplete anonymous parameter check for {id}"
                );
                Ok(output)
            };
            let before = [typed(false)?, typed(true)?];
            rename()?;
            for (test, previous) in [false, true].into_iter().zip(before) {
                ensure!(typed(test)? == previous, "changing {name} bound in {id} changed typed MIR (test={test})");
            }
        }
        let inspect = |test| inspect(test, "--bald-qualified-mir");
        let baseline = [inspect(false)?, inspect(true)?];
        let changes = rewrite()?;
        for (test, original) in [false, true].into_iter().zip(baseline) {
            if let Some(files) = inputs {
                let mut probe = self.driver()?;
                probe
                    .arg("--bald-inputs")
                    .arg("--sysroot")
                    .arg(&self.sysroot)
                    .arg("--extern")
                    .arg(format!("{name}={}", lib.display()));
                let output = checked(&mut self.staged_command(id, p, src, test, probe)?)?;
                ensure!(
                    files[usize::from(test)] == Self::parse_inventory(src, "input\t", &output)?,
                    "{name} edits changed the compiler file inventory (test={test})"
                );
            }
            let current = inspect(test).with_context(|| format!("use not covered by {name}"))?;
            if current != original {
                let line = original.lines().zip(current.lines()).take_while(|(a, b)| a == b).count();
                anyhow::bail!(
                    "changing {name} imports in {id} changed Rust MIR (test={test}) at line {} from {:?} to {:?}",
                    line + 1,
                    original.lines().nth(line),
                    current.lines().nth(line)
                );
            }
        }
        Ok(changes)
    }

    pub fn callback_tables(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        self.inspect_with(id, p, src, test, &["--bald-callbacks"])
    }

    pub fn raw_views(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        self.inspect_with(id, p, src, test, &["--bald-raw-views"])
    }

    pub fn abort_joins(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        self.inspect_with(id, p, src, test, &["--bald-abort-joins"])
    }

    pub fn tail_fields(&self, id: &str, p: &Package, test: bool) -> Result<String> {
        let mut cmd = self.driver()?;
        cmd.env("RUSTC_BOOTSTRAP", "1")
            .arg("--bald-tail-fields")
            .arg("-Zmir-opt-level=0")
            .arg("--sysroot")
            .arg(&self.sysroot);
        self.configure_mode(&mut cmd, id, p, &p.src, test)?;
        checked(&mut cmd)
    }

    pub fn union_moves(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        self.inspect_with(id, p, src, test, &["--bald-union-moves"])
    }

    pub fn derives(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        // The only compiler hook that sees the original output token
        // stream is conditional on incremental compilation. Never share
        // the directory. The adapter invokes the uncached expander.
        let fresh = tempfile::tempdir_in(self.dir.path())?;
        let mut cmd = self.driver()?;
        cmd.arg("--bald-derive")
            .arg("--sysroot")
            .arg(&self.sysroot)
            .env("RUSTC_BOOTSTRAP", "1")
            .arg("-Zcache-proc-macros")
            .arg(format!("-Cincremental={}", fresh.path().display()));
        self.configure_mode(&mut cmd, id, p, src, test)?;
        checked(&mut cmd)
    }

    // Use the compiler's path-based names for closures on both sides.
    // A closure inside a derive originally points at an invocation span.
    // Preserving source locations in observable values is a separate check.
    fn derive_mir(cmd: &mut Command) -> Result<String> {
        checked(cmd.env("RUSTC_BOOTSTRAP", "1").args(["-Zspan-free-formats", "-Zunpretty=mir"]))
    }

    pub fn derive_reference(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let mut cmd = Command::new("rustc");
        self.configure_mode(&mut cmd, id, p, src, test)?;
        Self::derive_mir(&mut cmd)
    }

    /// Rebuild the transformed source with no proc macro dependencies.
    /// The only original metadata we share is from macro-free subgraphs.
    pub fn materialized(&self, id: &str, p: &Package, src: &Path, test: bool) -> Result<String> {
        let tmp = self.dir.path();
        let root = tmp.join("materialized");
        std::fs::create_dir_all(&root)?;
        for name in crate::graph::closure(self.graph, &p.deps.iter().cloned().collect::<Vec<_>>())? {
            let file = format!("lib{}.rmeta", ident(&name));
            if !root.join(&file).is_file() {
                ensure!(self.macro_names(&self.graph[&name])?.is_empty(), "missing materialized dependency {name}");
                std::fs::hard_link(tmp.join(&file), root.join(&file))
                    .with_context(|| format!("missing reference metadata for {name}"))?;
            }
        }
        let command = || -> Result<Command> {
            let mut cmd = Command::new("rustc");
            configure_cargo(&mut cmd, p);
            cmd.args([
                "--edition",
                &p.edition,
                "--target",
                TARGET,
                "--crate-name",
                id,
                "--crate-type=lib",
                "--cap-lints=allow",
            ])
            .arg(src.join("lib.rs"))
            .arg("-L")
            .arg(format!("dependency={}", root.display()));
            for dep in &p.deps {
                let d = ident(dep);
                let lib = root.join(format!("lib{d}.rmeta"));
                cmd.arg("--extern").arg(format!("{}={}", p.extern_name(dep), lib.display()));
            }
            if test {
                self.with_tests(&mut cmd, p)?;
            }
            Ok(cmd)
        };
        let out = if test { root.join("checked.rmeta") } else { root.join(format!("lib{id}.rmeta")) };
        let deps = root.join("inputs.d");
        if deps.exists() {
            std::fs::remove_file(&deps)?;
        }
        checked(
            command()?
                .env("RUSTC_BOOTSTRAP", "1")
                .args(["-Zalways-encode-mir=yes", "-Zbinary-dep-depinfo"])
                .arg(format!("--emit=metadata={},dep-info={}", out.display(), deps.display())),
        )
        .context("checking without procedural macros")?;
        let paths = std::fs::read_to_string(&deps)?;
        ensure!(
            paths.lines().any(|line| line.ends_with("lib.rs:")) && !paths.lines().any(|line| line.ends_with(".so:")),
            "unexpected binary dependency after derive expansion"
        );
        Self::derive_mir(&mut command()?)
    }

    fn inspect_with(&self, id: &str, p: &Package, src: &Path, test: bool, options: &[&str]) -> Result<String> {
        let mut cmd = self.driver()?;
        cmd.args(options).arg("--sysroot").arg(&self.sysroot);
        self.configure_mode(&mut cmd, id, p, src, test)?;
        checked(&mut cmd)
    }
}

#[test]
fn only_the_compiler_is_shared_across_private_rechecks() -> Result<()> {
    use std::{fs, path::Path};
    let graph = Graph::new();
    let a = Resolver::new(&graph)?;
    let first = a.driver()?;
    let program = Path::new(first.get_program());
    let expected = crate::reports::digest(program)?;
    fs::write(a.dir.path().join("libprior.rmeta"), "unrelated input")?;
    let b = Resolver::new(&graph)?;
    let copy = b.driver()?;
    let other = Path::new(copy.get_program());
    assert_ne!(other, program);
    assert!(!b.dir.path().join("resolve.rs").exists());
    assert!(!b.dir.path().join("libprior.rmeta").exists());
    drop(a);
    assert!(!program.exists());
    assert_eq!(crate::reports::digest(other)?, expected);
    let src = b.dir.path().join("example");
    fs::create_dir(&src)?;
    fs::write(src.join("lib.rs"), "pub fn value()->u8 { 7 }")?;
    let p = Package { edition: "2024".into(), src: src.clone(), ..Default::default() };
    assert!(b.qualified_mir("example", &p, &src, false)?.contains("7_u8"));
    Ok(())
}
