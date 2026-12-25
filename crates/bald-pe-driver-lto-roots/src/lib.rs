//! The symbols a PE link's LTO code generation must keep: its entry, its
//! exports and the names it may need to decorate them.
use anyhow::Context as _;
use anyhow::Result;
use bald_coff::CoffObject;
use bald_pe_auto_export::filter::AutoExportFilter;
use bald_pe_export_request::parse_export;
use bald_pe_names::prefixes::Prefixes;
use bald_pe_write_types::{StdcallExports, find_mangle_by, lld_decorated};
use bstr::ByteSlice;
use rustc_hash::FxHashSet;
use std::cell::OnceCell;
use std::collections::BTreeSet;
use std::sync::Arc;
pub struct Roots<'a> {
    pub entry: &'a str,
    pub optional: &'a [Vec<u8>],
    pub exports: &'a [bald_pe_export_request::ExportRequest],
    pub export_all: bool,
    pub auto_export: bool,
    /// An i386 link, whose export names are C names: the symbol has `_`.
    pub i386: bool,
    pub stdcall: StdcallExports,
    pub filter: AutoExportFilter<'a>,
}
impl Roots<'_> {
    pub fn collect(&self, objects: &[Arc<CoffObject<'_>>]) -> Result<BTreeSet<String>> {
        let mut roots = BTreeSet::from([
            self.entry.to_owned(),
            "_tls_used".into(),
            "_load_config_used".into(),
            "__tls_used".into(),
            "__load_config_used".into(),
        ]);
        // Preserve definition order for findMangle's first match. Only
        // links with exports that need decoration build this symbol view.
        let definitions = OnceCell::new();
        let mut decorated = None;
        let defined = || {
            objects.iter().flat_map(|object| {
                object
                    .symbols
                    .iter()
                    .filter(|symbol| {
                        symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_WEAK_EXTERNAL
                            || symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL
                                && (symbol.section_number != 0 || symbol.value != 0)
                    })
                    .map(|symbol| object.symbol_name(&symbol))
            })
        };
        let mut export = |export: bald_pe_export_request::ExportRequest, directive: bool| -> Result<()> {
            let Some(local) = export.local_target() else { return Ok(()) };
            let target = std::str::from_utf8(local).context("non-UTF-8 LTO export target is unsupported")?;
            // MSVC directives already name their COFF symbols. The writer
            // decorates command-line/.def names and MinGW i386 directives.
            if directive && self.stdcall.msvc && (!self.i386 || !self.stdcall.mingw) {
                roots.insert(target.to_owned());
                return Ok(());
            }
            let as_written = !self.i386
                || if self.stdcall.msvc {
                    lld_decorated(export.target_name().as_bytes(), self.stdcall.mingw)
                } else {
                    export.target_name().starts_with(b"@")
                };
            let symbol = if as_written { target.to_owned() } else { format!("_{target}") };
            roots.insert(symbol.clone());
            if (self.i386 && self.stdcall.msvc && as_written) || !(self.stdcall.msvc || self.stdcall.fixup) {
                return Ok(());
            }
            let exact: &FxHashSet<&[u8]> = definitions.get_or_init(|| defined().collect());
            if !exact.contains(symbol.as_bytes())
                && let (names, prefixes) = decorated.get_or_insert_with(|| {
                    let names: Vec<_> = defined().filter(|name| name.contains(&b'@')).collect();
                    let prefixes = Prefixes::new(0..names.len());
                    (names, prefixes)
                })
                && let Some(mangled) = find_mangle_by(symbol.as_bytes(), self.i386, !self.stdcall.msvc, |prefix| {
                    prefixes.first(prefix, |at| names[at])
                })
                .or_else(|| {
                    self.stdcall.msvc.then(|| prefixes.undecorated(symbol.as_bytes(), self.i386, |at| names[at]))?
                })
            {
                roots.insert(String::from_utf8_lossy(names[mangled]).into_owned());
            }
            Ok(())
        };
        for value in self.exports {
            export(value.clone(), false)?;
        }
        for object in objects {
            for value in object.export_directives_in::<false>() {
                export(parse_export(value, &object.name)?, true)?;
            }
        }
        for object in objects {
            for value in object.directive_values(bald_coff_directive_option::DirectiveOption::Include) {
                roots.insert(std::str::from_utf8(value)?.to_owned());
            }
            for value in object.directive_values(bald_coff_directive_option::DirectiveOption::AlternateName) {
                if let Some((_, target)) = std::str::from_utf8(value)?.split_once('=') {
                    roots.insert(target.to_owned());
                }
            }
        }
        Ok(roots)
    }
}
