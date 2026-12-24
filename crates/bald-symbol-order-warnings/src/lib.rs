//! Classify symbols which a symbol ordering file cannot place.
use bald_dynamic::SharedObject;
use bald_input_types::FileRef;
use bald_layout_placement::Placement;
use bald_resolve_types::{Definition, Resolution};
use rustc_hash::FxHashMap;

/// The first file whose globals refer to each name warned about.
#[derive(Default)]
pub struct Referrers<'link> {
    asked: usize,
    /// How many files `first` covers.
    read: usize,
    first: FxHashMap<&'link [u8], usize>,
}
impl<'link> Referrers<'link> {
    /// Names before remembering what is read beats reading it again.
    const SCANNED: usize = 8;

    fn find<'a>(&mut self, files: &'a [FileRef<'link>], name: &[u8]) -> Option<&'a FileRef<'link>> {
        fn undefined<'link>(file: &FileRef<'link>) -> impl Iterator<Item = &'link [u8]> {
            let file = *file;
            file.symbols
                .iter()
                .skip(file.first_global)
                .filter(|symbol| symbol.is_undef())
                .map(move |symbol| file.sym_name(symbol))
        }
        self.asked += 1;
        if self.asked <= Self::SCANNED {
            return files.iter().find(|file| undefined(file).any(|own| own == name));
        }
        while !self.first.contains_key(name)
            && let Some(file) = files.get(self.read)
        {
            for own in undefined(file) {
                self.first.entry(own).or_insert(self.read);
            }
            self.read += 1;
        }
        self.first.get(name).map(|&file| &files[file])
    }
}

pub fn warn<'link>(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    (files, dsos, placements): (&[FileRef<'link>], &[SharedObject<'_>], &[&mut [Placement]]),
    referrers: &mut Referrers<'link>,
    resolution: &Resolution<'_>,
    (name, found, lld): (&[u8], bool, bool),
    list: &str,
) {
    let text = String::from_utf8_lossy(name);
    if !lld {
        if !found {
            diagnostics.warn(format_args!("{list}: no section defines `{text}`"));
        }
        return;
    }
    match resolution.lookup(name).map(|g| g.def) {
        Some(Definition::Section(id)) => {
            let file = files[id.file.index()];
            if let Some(section) = file.sym_real_section(id.sym.index()) {
                if placements[id.file.index()][section.index()].out_sec.output_section().is_none() {
                    diagnostics.warn(format_args!("{}: unable to order discarded symbol: {text}", file.name));
                }
            } else {
                diagnostics.warn(format_args!("{}: unable to order absolute symbol: {text}", file.name));
            }
        }
        Some(Definition::Absolute { .. } | Definition::LinkerDefined) => {
            diagnostics.warn(format_args!("unable to order absolute symbol: {text}"));
        }
        Some(Definition::Dynamic { source, .. }) if source.dso().is_some() => {
            let dso = &dsos[source.dso().unwrap().index()];
            diagnostics.warn(format_args!("{}: unable to order shared symbol: {text}", dso.name));
        }
        Some(Definition::WeakUndef | Definition::DeferredUndef | Definition::Dynamic { .. }) => {
            // lld names the file that first referred to the symbol.
            match referrers.find(files, name) {
                Some(file) => diagnostics.warn(format_args!("{}: unable to order undefined symbol: {text}", file.name)),
                None => diagnostics.warn(format_args!("unable to order undefined symbol: {text}")),
            }
        }
        Some(Definition::DiscardedCommon { .. }) => {
            diagnostics.warn(format_args!("unable to order discarded symbol: {text}"));
        }
        None if !found => match dsos.iter().find(|dso| dso.defs.contains_key(name)) {
            Some(dso) => diagnostics.warn(format_args!("{}: unable to order shared symbol: {text}", dso.name)),
            None => diagnostics.warn(format_args!("{list}: no such symbol: {text}")),
        },
        Some(Definition::Common { .. }) | None => {}
    }
}
