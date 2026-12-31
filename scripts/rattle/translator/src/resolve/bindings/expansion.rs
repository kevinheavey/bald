//! A source span passed through a macro is not proof that just one
//! argument changed. Require a single direct use of each edited operand
//! and compare the complete, expanded Rust text outside these operands.
//! Typed HIR and MIR checks still run separately on both builds.
use super::*;
use std::path::PathBuf;

impl Resolver<'_> {
    fn mask_command(&self, src: &Path, role: &str, sites: &[(PathBuf, usize, usize)]) -> Result<Command> {
        let mut probe = self.driver()?;
        probe.args(["--bald-binding-expansion", role, &sites.len().to_string()]);
        for (path, lo, hi) in sites {
            ensure!(path.is_relative() && lo < hi, "invalid operand span");
            let file = src.join(path);
            let file = file.to_str().context("non-Unicode operand path")?;
            probe.arg(format!("{file}:{lo}")).arg(format!("{file}:{hi}"));
        }
        Ok(probe)
    }

    pub(crate) fn method_expansion(
        &self,
        id: &str,
        p: &Package,
        src: &Path,
        test: bool,
        sites: &[(PathBuf, usize, usize)],
    ) -> Result<String> {
        let mut probe = self.mask_command(src, "method", sites)?;
        probe.arg("--sysroot").arg(&self.sysroot);
        let expanded = checked(&mut self.staged_command(id, p, src, test, probe)?)?;
        ensure!(
            expanded.starts_with("checked-call-expansion\n"),
            "expected each method once after expansion, {}",
            expanded.chars().take(320).collect::<String>()
        );
        Ok(expanded)
    }
}

impl CallCheck<'_, '_> {
    pub(crate) fn expansion(
        &self,
        lib: &Path,
        test: bool,
        role: &str,
        sites: &[(PathBuf, usize, usize)],
    ) -> Result<String> {
        self.expansion_view(lib, test, role, sites, None)
    }
    pub(super) fn expansion_view(
        &self,
        lib: &Path,
        test: bool,
        role: &str,
        sites: &[(PathBuf, usize, usize)],
        copy: Option<&Path>,
    ) -> Result<String> {
        let mut probe = self.resolver.mask_command(self.source, role, sites)?;
        if let Some(copy) = copy {
            probe.arg("--bald-control-source").arg(self.source).arg(copy);
        }
        probe.arg("--sysroot").arg(&self.resolver.sysroot);
        let expanded = checked(&mut self.configure(probe, lib, test)?)?;
        ensure!(
            expanded.starts_with("checked-call-expansion\n"),
            "expected a unique direct C {role} after expansion, {}",
            expanded.chars().take(320).collect::<String>()
        );
        Ok(expanded)
    }
}
