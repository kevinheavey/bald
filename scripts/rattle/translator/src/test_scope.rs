//! A Cargo library unit may have no dev edges. Compare its test failures
//! against the original unit, and reject every other diagnostic.
pub mod checks;
pub mod dev;
pub mod modules;
use crate::{
    graph::{Package, ident},
    resolve::Resolver,
};
use anyhow::{Result, ensure};
use std::collections::BTreeSet;

#[derive(Default, Debug, PartialEq, Eq)]
pub struct TestScope {
    pub missing: BTreeSet<String>,
    messages: Vec<String>,
}

fn classify(p: &Package, diagnostic: &str) -> Option<TestScope> {
    if p.test || p.dev_names.is_empty() {
        return None;
    }
    let mut scope = TestScope::default();
    for line in diagnostic.lines().filter(|l| l.starts_with("error")) {
        if line.starts_with("error: aborting due to ") {
            continue;
        }
        let name = [
            "error[E0432]: unresolved import `",
            "error[E0433]: cannot find module or crate `",
            "error[E0463]: can't find crate for `",
        ]
        .into_iter()
        .find_map(|prefix| line.strip_prefix(prefix))?
        .split_once('`')?
        .0
        .split("::")
        .next()?;
        if !p.dev_names.contains(name) || p.deps.iter().any(|n| ident(n) == name) {
            return None;
        }
        scope.missing.insert(name.to_owned());
        scope.messages.push(line.to_owned());
    }
    scope.messages.sort();
    (!scope.missing.is_empty()).then_some(scope)
}

pub(crate) fn needs_test_metadata(p: &Package, diagnostic: &str) -> bool {
    // Permit a retry, never approval. The rerun must fix every error.
    diagnostic.lines().any(|line| {
        // An explicit extern crate in dependency tests can encounter
        // several metadata files before Cargo supplies --extern. Retry
        // with the exact dev dependency. Never classify ambiguity as a
        // test gap if it persists.
        classify(p, line).is_some()
            || (!p.test
                && line
                    .strip_prefix("error[E0464]: multiple candidates for `rmeta` dependency `")
                    .and_then(|s| s.strip_suffix("` found"))
                    .is_some_and(|name| p.dev_names.contains(name) && !p.deps.iter().any(|dep| ident(dep) == name)))
    })
}

impl TestScope {
    pub fn inspect(
        id: &str,
        p: &Package,
        resolver: &Resolver<'_>,
        query: impl Fn() -> Result<String>,
    ) -> Result<(Option<String>, Self)> {
        match query() {
            Ok(text) => Ok((Some(text), Self::default())),
            Err(error) => {
                if !p.test
                    && !p.dev_names.is_empty()
                    && p.dev_names.iter().any(|name| error.to_string().contains(&format!("`{name}`")))
                    && resolver.supply_tests(id, p)?
                {
                    resolver.check_lints(id, p, &p.src, true)?;
                    return Ok((Some(query()?), Self::default()));
                }
                if let Some(observed) = classify(p, &error.to_string())
                    && let Err(initial) = resolver.check_lints(id, p, &p.src, true)
                    && classify(p, &initial.to_string()).as_ref() == Some(&observed)
                {
                    return Ok((None, observed));
                }
                Err(error)
            }
        }
    }

    pub fn recheck(&self, p: &Package, result: Result<()>) -> Result<()> {
        if self.missing.is_empty() {
            return result;
        }
        let Err(error) = result else { anyhow::bail!("test dependencies changed after rewriting") };
        ensure!(
            classify(p, &error.to_string()).as_ref() == Some(self),
            "test diagnostics changed after rewriting: {error}"
        );
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ambiguous_dev_metadata_is_only_a_retry() {
        let mut p = Package::default();
        p.dev_names.insert("example".into());
        let error = "error[E0464]: multiple candidates for `rmeta` dependency `example` found";
        assert!(needs_test_metadata(&p, error));
        assert!(classify(&p, error).is_none());
        assert!(!needs_test_metadata(&p, &error.replace("example", "other")));
        assert!(!needs_test_metadata(&p, &error.replace("rmeta", "rlib")));
        p.deps.insert("example".into());
        assert!(!needs_test_metadata(&p, error));
        p.deps.clear();
        p.test = true;
        assert!(!needs_test_metadata(&p, error));
    }
    #[test]
    fn unrelated_errors_are_never_covered_by_a_dev_gap() {
        let mut p = Package::default();
        p.dev_names.insert("rand".into());
        let missing = "error[E0432]: unresolved import `rand`";
        let scope = classify(&p, missing).unwrap();
        for msg in [
            "error[E0432]: unresolved import `nix`",
            "error[E0433]: cannot find module or crate `rand_extra` in this scope",
            "error[E0599]: no method named `foo`",
            "error: malformed macro",
            "error: internal compiler error",
        ] {
            assert!(classify(&p, &format!("{missing}\n{msg}")).is_none());
        }
        assert!(scope.recheck(&p, Err(anyhow::anyhow!("{missing}\n{missing}"))).is_err());
        p.deps.insert("rand".into());
        assert!(classify(&p, missing).is_none());
        p.deps.clear();
        p.test = true;
        assert!(classify(&p, missing).is_none());
    }
}
