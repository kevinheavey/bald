//! Link policy in clang-cl objects. Never search paths from a directive.
//! The caller supplies the files in first-request order, including imports.
use anyhow::{Context, Result, bail, ensure};
use object::read::coff::{CoffFile, ImageSymbol};
use object::{LittleEndian as LE, SymbolIndex, pe};
use std::collections::BTreeMap;
use std::path::Path;

#[derive(Default)]
pub struct Defaults<'a> {
    libraries: Vec<String>,
    aliases: BTreeMap<&'a str, &'a str>,
}

impl<'a> Defaults<'a> {
    // Only literal library basenames and one-step aliases. Command-line
    // quoting, substitutions and paths would need a different contract.
    pub fn directives(&mut self, data: &'a [u8], direct: bool) -> Result<()> {
        for token in str::from_utf8(data)?.split_ascii_whitespace() {
            let (option, value) = token.split_once(':').context("unsupported COFF directive")?;
            if option.eq_ignore_ascii_case("/defaultlib") {
                let lib = value.to_ascii_lowercase();
                ensure!(
                    lib.strip_suffix(".lib")
                        .is_some_and(|s| !s.is_empty()
                            && s.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))),
                    "expected literal default library"
                );
                if !self.libraries.contains(&lib) {
                    ensure!(direct, "new default library from an extracted member");
                    self.libraries.push(lib);
                }
            } else if option.eq_ignore_ascii_case("/alternatename") {
                let (from, to) = value.split_once('=').context("missing alternate name")?;
                ensure!(direct && !value.contains(['"', '\\']) && !to.contains('='), "unsupported alternate name");
                self.alias(from, to)?;
            } else {
                bail!("unsupported COFF directive {option}");
            }
        }
        Ok(())
    }

    pub fn alias(&mut self, from: &'a str, to: &'a str) -> Result<()> {
        ensure!(from != to && !from.is_empty() && !to.is_empty(), "invalid alias");
        ensure!(self.aliases.insert(from, to).is_none(), "duplicate alias {from}");
        Ok(())
    }

    pub fn bind<T: Copy>(&self, paths: &[String], defs: &mut BTreeMap<&'a str, T>) -> Result<()> {
        let mut files = paths.iter().map(|s| Path::new(s).file_name().and_then(|s| s.to_str()));
        for name in &self.libraries {
            ensure!(
                files.next().flatten().is_some_and(|s| s.eq_ignore_ascii_case(name)),
                "expected default library {name}"
            );
        }
        ensure!(files.next().is_none(), "unexpected default library");
        for (&from, &to) in &self.aliases {
            ensure!(!self.aliases.contains_key(to), "chained alias {from}");
            let &target = defs.get(to).with_context(|| format!("undefined alias target {to}"))?;
            // A concrete definition takes precedence over /alternatename.
            defs.entry(from).or_insert(target);
        }
        Ok(())
    }

    pub fn alias_count(&self) -> usize {
        self.aliases.len()
    }
}

/// The weak alias in an old-names archive points at an ordinary external
/// symbol by raw symbol-table index, never at an auxiliary record.
pub fn weak<'a>(file: &CoffFile<'a>, index: SymbolIndex) -> Result<(&'a str, &'a str)> {
    let table = file.coff_symbol_table();
    let s = table.symbol(index)?;
    ensure!(
        s.storage_class() == pe::IMAGE_SYM_CLASS_WEAK_EXTERNAL
            && s.section_number() == 0
            && s.value() == 0
            && s.number_of_aux_symbols() == 1,
        "invalid weak external"
    );
    let record = table.aux_weak_external(index)?;
    ensure!(record.weak_search_type.get(LE) == pe::IMAGE_WEAK_EXTERN_SEARCH_ALIAS, "unsupported weak search");
    let ordinal = record.weak_default_sym_index.get(LE) as usize;
    let (_, target) = table.iter().find(|(i, _)| i.0 == ordinal).context("invalid weak target index")?;
    ensure!(
        target.storage_class() == pe::IMAGE_SYM_CLASS_EXTERNAL && target.section_number() == 0 && target.value() == 0,
        "expected external weak target"
    );
    Ok((str::from_utf8(s.name(table.strings())?)?, str::from_utf8(target.name(table.strings())?)?))
}

#[cfg(test)]
mod tests {
    use super::Defaults;
    use std::collections::BTreeMap;

    #[test]
    fn first_request_order_and_provider_precedence() {
        let mut policy = Defaults::default();
        policy.directives(b" /DEFAULTLIB:a.lib /defaultlib:B.LIB /alternatename:x=y", true).unwrap();
        policy.directives(b" /DEFAULTLIB:A.lib", false).unwrap();
        let mut defs = BTreeMap::from([("y", 7)]);
        assert!(policy.bind(&["b.lib".into(), "a.lib".into()], &mut defs).is_err());
        let paths = ["dir/a.lib".into(), "b.lib".into()];
        policy.bind(&paths, &mut defs).unwrap();
        assert_eq!(defs["x"], 7);
        defs.insert("x", 9);
        policy.bind(&paths, &mut defs).unwrap();
        assert_eq!(defs["x"], 9);
    }

    #[test]
    fn reject_unmodeled_policy() {
        for value in ["/DEFAULTLIB:../a.lib", "/DEFAULTLIB:\"name.lib\"", "/include:x", "/alternatename:x=x"] {
            assert!(Defaults::default().directives(value.as_bytes(), true).is_err());
        }
        assert!(Defaults::default().directives(b"/defaultlib:new.lib", false).is_err());
        let mut policy = Defaults::default();
        policy.alias("a", "b").unwrap();
        policy.alias("b", "a").unwrap();
        assert!(policy.bind(&[], &mut BTreeMap::from([("a", 7)])).is_err());
    }
}
