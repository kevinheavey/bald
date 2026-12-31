//! Check the same crate with its actual ellipsis declaration, a Rust
//! re-export of that declaration, and Rattle's specialized signatures.
use super::*;

pub(crate) struct CallCheck<'a, 'g> {
    pub resolver: &'a Resolver<'g>,
    pub name: &'a str,
    pub package: &'a Package,
    pub provider: &'a str,
    pub source: &'a Path,
}

pub(crate) struct Snapshot {
    pub sites: Vec<String>,
    pub reborrows: Vec<serde_json::Value>,
    control: Option<String>,
    pub(super) declarations: String,
    pub(super) mir: String,
    pub(super) wanted: Vec<String>,
    pub(super) seen: Vec<String>,
    pub(super) test: bool,
}

impl CallCheck<'_, '_> {
    pub(super) fn configure(&self, cmd: Command, lib: &Path, test: bool) -> Result<Command> {
        self.resolver.staged_supplier(
            &ident(self.name),
            self.package,
            self.source,
            test,
            cmd,
            Some((self.provider, lib)),
        )
    }

    pub(crate) fn recheck_dispatch(&self, fixed: &Path, prior: &crate::forward::Applied) -> Result<()> {
        let mut observed = Vec::new();
        for test in [false, true] {
            let driver = self.resolver.concrete_driver()?;
            observed.push(checked(&mut self.configure(driver, fixed, test)?)?);
        }
        prior
            .recheck(self.package, self.source, &observed)
            .context("checking method dispatch with fixed C declarations")
    }

    pub fn unused(&self, rust: &Path, test: bool) -> Result<Vec<serde_json::Value>> {
        let mut cmd = Command::new("rustc");
        cmd.arg("--cap-lints=allow");
        self.resolver.unused_spans(self.configure(cmd, rust, test)?)
    }

    pub(super) fn mir(&self, lib: &Path, test: bool) -> Result<String> {
        self.mir_view(lib, test, None)
    }
    pub(super) fn mir_view(&self, lib: &Path, test: bool, copy: Option<&Path>) -> Result<String> {
        let mut cmd = self.resolver.qualified_command(self.source, "diagnostics")?;
        if let Some(copy) = copy {
            cmd.arg("--bald-control-source").arg(self.source).arg(copy);
        }
        let mir = checked(&mut self.configure(cmd, lib, test)?)?;
        ensure!(!mir.is_empty(), "missing MIR during variadic adaptation");
        Ok(mir)
    }

    fn inspect(&self, lib: &Path, test: bool, mode: &str) -> Result<Snapshot> {
        let r = self.resolver;
        let mut probe = r.driver()?;
        probe.args([mode, &ident(self.provider), "--sysroot"]).arg(&r.sysroot);
        let output = checked(&mut self.configure(probe, lib, test)?)?;
        let mut declarations = String::new();
        let mut sites = Vec::new();
        let mut refs = Vec::new();
        let mut wanted = Vec::new();
        let mut seen = Vec::new();
        for line in output.split_inclusive('\n') {
            if line.starts_with("expose\t") || line.starts_with("exposed\t") {
                ensure!(mode == "--bald-binding-sites", "unexpected variadic conversion");
                let slots = if line.starts_with("expose\t") { &mut wanted } else { &mut seen };
                slots.push(line.trim_end_matches('\n').to_owned());
            } else if line.starts_with("site\t") {
                ensure!(mode == "--bald-binding-sites", "unexpected call location");
                sites.push(line.trim_end_matches('\n').to_owned());
            } else if line.starts_with("atomic_borrow\t")
                || line.starts_with("local_borrow\t")
                || line.starts_with("constant_borrow\t")
            {
                ensure!(mode == "--bald-binding-sites", "unexpected variadic reference");
                refs.push(line.trim_end_matches('\n'));
            } else {
                declarations.push_str(line);
            }
        }
        ensure!(
            !declarations.lines().any(|row| row.starts_with("unsupported\t"))
                && declarations.ends_with(&format!("complete\t{}\n", ident(self.provider))),
            "invalid binding check: {declarations}"
        );
        if mode == "--bald-binding-sites" {
            // A reborrow comparison requires a site for every promoted
            // reference type in this particular library or test build.
            use std::collections::BTreeSet;
            let mut expected = BTreeSet::new();
            for row in declarations.lines().filter(|r| r.starts_with("variadic\t")) {
                let args = row.split('\t').nth(4).context("missing promoted argument list")?;
                expected.extend(args.split(',').filter(|t| t.starts_with('&')));
            }
            ensure!(
                refs.iter().filter_map(|row| row.rsplit('\t').next()).collect::<BTreeSet<_>>() == expected,
                "promoted reference types changed in the reborrow inventory"
            );
        }
        let mir = self.mir(lib, test)?;
        let mut reborrows = Vec::new();
        // Conversions change byte positions. The second inspection
        // after those edits builds the explicit reborrow control.
        let control = if refs.is_empty() || !wanted.is_empty() {
            None
        } else {
            let tmp = tempfile::tempdir()?;
            let copy = tmp.path().join("src");
            let prepared = control::prepare(self.source, &copy, &refs)?;
            ensure!(
                self.expansion(lib, test, "argument", &prepared.inputs)?
                    == self.expansion_view(lib, test, "argument", &prepared.outputs, Some(&copy))?,
                "reborrow changed expanded syntax elsewhere"
            );
            reborrows = prepared.edits;
            Some(self.mir_view(lib, test, Some(&copy))?)
        };
        Ok(Snapshot { sites, declarations, mir, test, control, reborrows, wanted, seen })
    }

    pub fn sites(&self, rust: &Path, test: bool) -> Result<Snapshot> {
        self.inspect(rust, test, "--bald-binding-sites")
    }

    #[cfg(test)]
    pub fn check(&self, before: &Snapshot, rust: &Path, fixed: &Path, aliases: &Aliases) -> Result<()> {
        self.check_projection(before, rust, (self, fixed), aliases)
    }

    pub fn check_projection(
        &self,
        before: &Snapshot,
        rust: &Path,
        model: (&CallCheck<'_, '_>, &Path),
        aliases: &Aliases,
    ) -> Result<()> {
        let original = self.inspect(rust, before.test, "--bald-binding-replay")?;
        ensure!(
            original.declarations == before.declarations && original.mir == before.mir,
            "specialization changed the variadic Rust call or its surrounding code"
        );
        let model = model.0.inspect(model.1, before.test, "--bald-binding-model")?;
        let (expected, paths) = fixed_imports(&before.declarations, aliases)?;
        ensure!(model.declarations == expected, "specialized argument types or C symbols changed");
        // Compare in reverse. Several aliases may have one original name,
        // but each alias must name exactly one original direct callee.
        moved::check(&model.mir, before.control.as_ref().unwrap_or(&before.mir), &paths)
    }
}
