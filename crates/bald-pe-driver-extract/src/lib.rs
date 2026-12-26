use anyhow::{Context, Result};
use bald_coff_archive as coff_archive;
use bald_pe_driver_lto::lto;
use bald_pe_extract_types::{ExportRoots, ExtractionCache, ParsedCoff};
use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
use std::path::{Path, PathBuf};
use std::sync::Arc;

pub mod import_wrap;
pub mod stdcall;
pub mod wrapping;

/// What extraction keeps between default-library rounds.
#[derive(Default)]
pub struct Fallbacks<'a> {
    /// Each default library's input slot and the object that requested it.
    pub requesters: Vec<(usize, String)>,
    /// Each library's names in lld-link's walk order, kept across rounds.
    pub library_indexes: rustc_hash::FxHashMap<usize, bald_pe_library_index::LibraryIndex>,
    /// The name table whose IDs `library_indexes` and `checkpoint` hold.
    pub names: u64,
    /// `/FORCE:MULTIPLE`, under which lld-link accepts duplicates.
    pub force_multiple: bool,
    pub checkpoint: bald_pe_extract_traverse::Checkpoint<'a>,
    /// lld-link's resolution of directives' library names.
    pub speller: Option<bald_pe_driver_paths::Speller<'a>>,
}
impl<'a> Fallbacks<'a> {
    /// Keep a round's result for the next to continue, instead of walking
    /// again, when that round adds only the auto-import object.
    pub fn hand_back(&mut self, objects: Vec<ParsedCoff<'a>>, imports: Vec<coff_archive::ShortImport>) {
        if let bald_pe_extract_traverse::Checkpoint::Gnu(walk) = &mut self.checkpoint {
            walk.hand_back(objects, imports);
        }
    }
}

/// Consume both sources of cached object handles before handing the live
/// selection to the writer. No handle can escape from the returned selection.
/// A link without archives numbers no names, so it has no table: looking there
/// first would only be wasted.
pub fn finish<'a>(
    par: &bald_par::Par,
    cache: ExtractionCache<'a>,
    _: Fallbacks<'a>,
    objects: Vec<ParsedCoff<'a>>,
) -> (Option<Arc<dyn bald_coff::SymbolNames + 'a>>, Selection<'a>) {
    // Freed by several workers: a large link has millions of names here.
    let ExtractionCache { names, archives, symbols, objects: cached, definers, definer_ranks, .. } = cache;
    par.join(
        |par| par.join(|_| drop(archives), |_| drop(cached)),
        |par| par.join(|_| drop(symbols), |_| drop((definers, definer_ranks))),
    );
    let names = (names.symbol_count() != 0).then(|| Arc::new(Finished { names }) as Arc<dyn bald_coff::SymbolNames>);
    (names, Selection(objects))
}

pub struct Selection<'a>(Vec<ParsedCoff<'a>>);
type RetainedImports<'a> = (rustc_hash::FxHashSet<&'a [u8]>, rustc_hash::FxHashMap<Vec<u8>, Vec<u8>>);

impl<'a> Selection<'a> {
    pub fn objects(&self) -> impl Iterator<Item = &bald_coff::CoffObject<'a>> {
        self.0.iter().map(Arc::as_ref)
    }

    /// Reuse each summary allocation until the LTO session can be dropped.
    /// Native inputs do not need an extra reference-count operation.
    pub fn replace_summaries(&mut self, lto: &lto::Lto<'_, 'a>, retained: Option<&RetainedImports<'_>>) -> Result<()> {
        if !lto.has_summaries() {
            return Ok(());
        }
        for slot in &mut self.0 {
            let view = if let Some((selected, aliases)) = retained {
                lto.directive_view_with_imports(slot.data, selected, aliases)?
            } else {
                lto.directive_view(slot.data)
            };
            let Some(bytes) = view else { continue };
            let data = slot.data;
            let object = Arc::get_mut(slot).context("COFF summary is still shared after extraction")?;
            let mut directives = bald_coff::CoffObject::parse(std::mem::take(&mut object.name), bytes)?;
            directives.origin = object.origin;
            directives.lto_summary = Some(lto.defined_names(data)?);
            if lto.gnu_ld() {
                directives.retain_gnu_directives();
            }
            *object = directives;
        }
        Ok(())
    }

    /// The objects, which nothing else may hold; moved out in parallel, as a
    /// large link has tens of megabytes of them, to where there is room for
    /// the few that the linker adds.
    pub fn into_owned(mut self, par: &bald_par::Par) -> Result<Vec<bald_coff::CoffObject<'a>>> {
        const SHARED: &str = "COFF input is still shared after extraction";
        anyhow::ensure!(par.iter_mut(&mut self.0).all(|object| Arc::get_mut(object).is_some()), SHARED);
        let mut objects = Vec::with_capacity(self.0.len() + 16);
        par.into_iter(self.0).map(|object| Arc::into_inner(object).expect(SHARED)).collect_into_vec(&mut objects);
        Ok(objects)
    }
}

#[test]
fn selection_consumes_live_objects_without_cloning_shared_inputs() {
    let data = bald_pe_driver_directives::object(0x8664, &[]).unwrap();
    let object = Arc::new(bald_coff::CoffObject::parse("input.obj", &data).unwrap());
    let finish = |object| {
        bald_test_support_par::par(|par| finish(par, ExtractionCache::default(), Fallbacks::default(), vec![object]))
    };
    let (_, shared) = finish(Arc::clone(&object));
    assert!(bald_test_support_par::par(|par| shared.into_owned(par)).is_err());
    let name = object.name.as_ptr();
    let (_, selected) = finish(object);
    let selected = bald_test_support_par::par(|par| selected.into_owned(par)).unwrap();
    assert_eq!(selected[0].name.as_ptr(), name);
}

/// Extraction's finished name table, with its names' hashes by ID.
struct Finished<'a> {
    names: bald_pe_archive_names::ArchiveNames<'a>,
}
impl bald_coff::SymbolNames for Finished<'_> {
    fn table(&self) -> u64 {
        self.names.table()
    }
    fn count(&self) -> usize {
        self.names.symbol_count()
    }
    fn lookup(&self, name: &[u8]) -> Option<usize> {
        self.names.lookup(name)
    }
    fn name(&self, id: usize) -> Option<&[u8]> {
        self.names.name(id)
    }
    fn hash(&self, id: usize) -> Option<u64> {
        self.names.hash_of(id)
    }
}

/// Parse eager COFF objects and lazily extract the live members of every
/// archive currently in the PE input list. Kept separate from `bald_pe_driver::link` so
/// `/DEFAULTLIB:` discovery can append another archive and either reuse the
/// ordered result or restart against the enlarged stable byte store.
#[expect(clippy::too_many_arguments, reason = "each round of default-library discovery passes the whole input set")]
pub fn extract_coff_inputs<'a>(
    par: &bald_par::Par,
    paths: &[std::path::PathBuf],
    datas: &[&'a [u8]],
    entry: &str,
    mut exports: ExportRoots<'_>,
    (lazy, fallbacks): (&[bool], &mut Fallbacks<'a>),
    cache: &mut ExtractionCache<'a>,
    lto: &mut lto::Lto<'_, 'a>,
    phase: &mut dyn FnMut(&str),
) -> Result<(Vec<ParsedCoff<'a>>, Vec<coff_archive::ShortImport>)> {
    use bald_pe_extract_traverse::Checkpoint;
    // An extraction reset, as after LTO, numbers the names again: IDs kept
    // under the old table would stand for other names.
    if std::mem::replace(&mut fallbacks.names, cache.names.table()) != cache.names.table() {
        fallbacks.library_indexes.clear();
        fallbacks.checkpoint = Checkpoint::Empty;
    }
    let snapshot = match std::mem::take(&mut fallbacks.checkpoint) {
        Checkpoint::Gnu(snapshot) => Some(snapshot),
        other @ (Checkpoint::Empty | Checkpoint::Lld(_)) => {
            fallbacks.checkpoint = other;
            None
        }
    };
    // lld-link reads these once its queue drains, after any a directive names.
    cache.deferred_libraries = (fallbacks.requesters.iter())
        .filter(|(_, by)| by == "<command line>" || by == "/INFERASANLIBS")
        .map(|&(slot, _)| slot)
        .collect();
    let (objects, imports) = match bald_pe_extract_load::prepare(par, paths, datas, entry, lazy, cache, lto, phase)? {
        bald_pe_extract_load::Prepared::Complete(objects, imports) => (objects, imports),
        bald_pe_extract_load::Prepared::Eager(objects) => {
            use bald_pe_extract_resume::Resumed;
            let objects = match snapshot.filter(|_| !lto.has_ir()) {
                Some(snapshot) => {
                    match bald_pe_extract_resume::resume(par, snapshot, (paths, entry), objects, cache)? {
                        Resumed::Done(objects, imports, snapshot) => {
                            fallbacks.checkpoint = Checkpoint::Gnu(snapshot);
                            phase("pe-archive-extract");
                            return Ok((objects, imports));
                        }
                        Resumed::Restart(objects) => objects,
                    }
                }
                None => objects,
            };
            exports.i386 |=
                objects.iter().any(|object| object.header.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386);
            // Proving a retained selection parses and hashes every member of every
            // archive, costing more than extraction, which parses only selected members.
            bald_pe_extract_traverse::extract(
                par,
                bald_pe_extract_traverse::Input {
                    paths,
                    datas,
                    entry,
                    exports,
                    objects,
                    cache,
                    lto,
                    phase,
                    requesters: &fallbacks.requesters,
                    library_indexes: &mut fallbacks.library_indexes,
                    force_multiple: fallbacks.force_multiple,
                    resume: &mut fallbacks.checkpoint,
                    speller: fallbacks.speller.as_deref(),
                },
            )?
        }
    };
    if let Some(count) = cache.stage_one.as_ref().map(|(count, _)| *count) {
        let libraries = stage_one_libraries(par, cache, count, &fallbacks.requesters, &objects);
        cache.stage_one = Some((count, libraries));
    }
    Ok((objects, imports))
}

/// The libraries lld-link has read when it infers the entry: a library is
/// read before the late roots if the command line names it, or if the object
/// that named it is among the first `count` of `objects`, which loaded before
/// them. A round that reuses the last selection walks nothing, but its
/// objects are the same and its new libraries' requesters are known.
fn stage_one_libraries(
    par: &bald_par::Par,
    cache: &ExtractionCache<'_>,
    count: usize,
    requesters: &[(usize, String)],
    objects: &[ParsedCoff<'_>],
) -> Vec<usize> {
    let early = &objects[..count.min(objects.len())];
    let named: rustc_hash::FxHashSet<&str> = requesters.iter().map(|(_, by)| by.as_str()).collect();
    let objects: Vec<&str> =
        par.iter(early).map(|object| object.name.as_str()).filter(|name| named.contains(name)).collect();
    let objects: rustc_hash::FxHashSet<&str> = objects.into_iter().collect();
    let command_line = bald_coff_types::SyntheticObject::CommandLine.name();
    let mut requester = rustc_hash::FxHashMap::default();
    for (library, by) in requesters {
        requester.entry(*library).or_insert(by.as_str());
    }
    let mut slots: Vec<usize> = (cache.archives.keys().copied())
        .filter(|slot| {
            (requester.get(slot)).is_none_or(|&by| by == command_line || by == "/INFERASANLIBS" || objects.contains(by))
        })
        .collect();
    slots.sort_unstable();
    slots
}

/// The input list a default library is appended to: paths, bytes, archive
/// origins, and each library's slot and requester.
type Inputs<'b, 'a> = (
    &'b mut Vec<PathBuf>,
    &'b mut Vec<&'a [u8]>,
    &'b mut rustc_hash::FxHashMap<PathBuf, u32>,
    &'b mut Vec<(usize, String)>,
);

/// Add every default library the objects name, in order, in one extraction
/// round (each still binds a name first, as lld-link reads them in turn),
/// noting each one's slot and requester. Whether any was.
///
/// lld-link mode's walk reads each library when its requester loads, and
/// every round replays that walk with all libraries known so far, so a
/// round's libraries need not arrive one at a time. That holds for an entry
/// still to infer too: inference reruns each round with every library known
/// so far, whether they arrived together or one per round.
pub fn add_next_pe_default_libraries<'a>(
    par: &bald_par::Par,
    objects: &[ParsedCoff<'_>],
    cache: &mut bald_pe_driver_paths::DefaultLibraryCache,
    (dirs, suppress_all, lld_link): (&[PathBuf], bool, bool),
    recorder: bald_input_cache_state::CacheRecorder<'_>,
    (paths, datas, origins, requested): Inputs<'_, 'a>,
    read: impl Fn(&Path) -> Result<&'a [u8]>,
) -> Result<bool> {
    let mut added = false;
    let mut requests = bald_pe_driver_paths::LibraryRequests::of(par, objects);
    if lld_link && !requests.is_empty() {
        cache.index_loaded(par);
    }
    while let Some((path, source, mode)) =
        bald_pe_driver_paths::next_pe_default_library(&mut requests, cache, dirs, suppress_all, lld_link, recorder)?
    {
        let data = if mode == bald_pe_driver_paths::LibraryMode::Promote
            && let Some(slot) = par.iter(&**paths).position_first(|input| *input == path)
        {
            datas[slot]
        } else {
            read(&path).map_err(|e| {
                e.context(format!("cannot read default library {} requested by {source}", path.display()))
            })?
        };
        if let Some(slot) = cache.add(par, (paths, datas), (path, data, mode), origins)? {
            requested.push((slot, source));
        }
        added = true;
    }
    let missing = std::mem::take(&mut cache.missing);
    anyhow::ensure!(added || missing.is_empty(), "{}", missing.join("\n\n"));
    Ok(added)
}

/// [`Inputs`] with the extraction's fallbacks for the requesters: the
/// extraction cache holds the archive origins.
type EagerInputs<'b, 'a> = (&'b mut Vec<PathBuf>, &'b mut Vec<&'a [u8]>, &'b mut Fallbacks<'a>);

/// Add the default libraries the command line's objects and its own
/// `/DEFAULTLIB`s name before the first walk, as lld-link reads them before
/// any library member. Otherwise the first walk runs without them, only to
/// be replayed once they are added. Whether any was.
#[expect(clippy::too_many_arguments, reason = "the inputs of both preparation and default-library discovery")]
pub fn add_eager_default_libraries<'a>(
    par: &bald_par::Par,
    (entry, lazy): (&str, &[bool]),
    cache: &mut ExtractionCache<'a>,
    lto: &mut lto::Lto<'_, 'a>,
    phase: &mut dyn FnMut(&str),
    libraries: &mut bald_pe_driver_paths::DefaultLibraryCache,
    search: (&[PathBuf], bool, bool),
    recorder: bald_input_cache_state::CacheRecorder<'a>,
    (paths, datas, fallbacks): EagerInputs<'_, 'a>,
    read: impl Fn(&Path) -> Result<&'a [u8]>,
) -> Result<bool> {
    fallbacks.speller = Some(libraries.speller(search.0, recorder));
    // A retained selection is reused as it stands.
    if cache.completed.is_some() {
        return Ok(false);
    }
    let objects = match bald_pe_extract_load::prepare(par, paths, datas, entry, lazy, cache, lto, phase)? {
        bald_pe_extract_load::Prepared::Eager(objects) | bald_pe_extract_load::Prepared::Complete(objects, _) => {
            objects
        }
    };
    let inputs = (paths, datas, &mut cache.archive_origins, &mut fallbacks.requesters);
    add_next_pe_default_libraries(par, &objects, libraries, search, recorder, inputs, read)
}

/// lld-link's warning for each import library whose `DllMain` it skipped
/// (see `bald_pe_library_index::imported_dll_main`), when `warn`.
pub fn imported_dll_main_warnings(
    par: &bald_par::Par,
    cache: &ExtractionCache<'_>,
    paths: &[PathBuf],
    i386: bool,
    warn: bool,
) -> Vec<bald_pe_warning::Warning> {
    // Every archive's whole index, in parallel: serially 15 ms of Chromium's.
    use bald_par::ParIteratorExt as _;
    use rayon::prelude::*;
    let archives: Vec<_> = cache.archives.iter().filter(|_| warn).collect();
    let mut slots: Vec<usize> = par
        .into_iter(archives)
        .filter_map_par(|par, (&slot, archive)| {
            let skipped =
                |&(name, offset): &(&[u8], u64)| bald_pe_library_index::imported_dll_main(archive, name, offset, i386);
            par.iter(archive.index.as_slice()).any(skipped).then_some(slot)
        })
        .collect();
    slots.sort_unstable();
    (slots.into_iter())
        .map(|slot| {
            format!(
                "{}: skipping imported DllMain symbol [importeddllmain]\nNOTE: this might be a mistake when the \
                 DLL/library was produced.",
                paths[slot].display()
            )
            .into()
        })
        .collect()
}
