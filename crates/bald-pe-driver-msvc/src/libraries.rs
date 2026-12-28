//! Resolve selected /DEFAULTLIB directives while the compiler still has
//! the original IR. Reuse the driver's overlay, suppression and path cache.
use super::{Inputs, Kind, Manifest, classify, is_archive, thin};
use anyhow::{Context, Result, ensure};
use bald_c2_inputs::resolver::{Originals, Resolver};
use bald_coff::CoffObject;
use bald_coff_archive::{Archive, Member, Members, SymbolIndex};
use bald_input_load::{InputContext, mmap_input};
use bald_par::ParIteratorExt as _;
use bald_pe_driver_paths::{LibraryMode, LibraryRequests, next_pe_default_library};
use rayon::iter::{IndexedParallelIterator, ParallelIterator};
use rustc_hash::{FxHashMap, FxHashSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

pub(super) struct Search<'v, 'a> {
    pub par: &'v bald_par::Par,
    pub context: &'v InputContext<'a>,
    pub dirs: &'v [PathBuf],
    pub machine: u16,
    pub external: Option<PathBuf>,
    pub work: &'v Path,
    pub thin: &'v mut thin::Catalog<'a>,
    pub state: Option<&'v mut super::state::Outputs>,
    pub profile_cache: Option<Box<bald_c2_driver::profile::cache::Cache>>,
    pub command: &'v [String],
    pub directives: Vec<u8>,
    pub index: Index<'a>,
    pub optional: &'v [String],
    pub globs: Vec<bald_symbol_pattern::Pattern>,
    pub inputs: Inputs<'v, 'a>,
    pub kinds: &'v mut Vec<Kind>,
}

struct Library<'a> {
    slot: usize,
    members: Members<'a>,
    symbols: SymbolIndex<'a>,
    owners: FxHashMap<&'a [u8], usize>,
    sent: FxHashSet<u64>,
}

#[derive(Default)]
pub(super) struct Index<'a> {
    libraries: Vec<Library<'a>>,
}

impl<'a> Library<'a> {
    fn read(par: &bald_par::Par, slot: usize, data: &'a [u8]) -> Result<Self> {
        let (mut symbols, _, members) = Archive::parse_index(par, data)?;
        // Keep each member's names together without allocating a vector per
        // member. The first linker member is normally already in this order.
        if !symbols.is_sorted_by_key(|s| s.1) {
            symbols.sort_by_key(|s| s.1);
        }
        let mut first = 0;
        let mut owners = FxHashMap::default();
        owners.reserve(symbols.len());
        for (i, &(name, offset)) in symbols.iter().enumerate() {
            if symbols[first].1 != offset {
                first = i;
            }
            owners.entry(name).or_insert(first);
        }
        Ok(Self { slot, members, symbols, owners, sent: FxHashSet::default() })
    }
}

fn stage(dir: Option<&Path>, i: usize, data: &[u8], kind: &Kind) -> Result<()> {
    if let Some(dir) = dir
        && !matches!(kind, Kind::Native)
    {
        let ext = if is_archive(data) { "lib" } else { "obj" };
        std::fs::write(dir.join(format!("{i}.{ext}")), data)?;
    }
    Ok(())
}

impl Resolver for Search<'_, '_> {
    fn originals(&self) -> Option<Originals<'_>> {
        Some(Originals { bytes: self.inputs.1, paths: self.context.host_input_paths().then_some(self.inputs.0) })
    }

    fn stage_companion(&mut self, dir: &Path) -> Result<()> {
        self.external = Some(dir.to_owned());
        for (i, (data, kind)) in self.inputs.1.iter().zip(self.kinds.iter()).enumerate() {
            stage(Some(dir), i, data, kind)?;
        }
        Ok(())
    }

    fn libraries(&mut self, directives: &[u8]) -> Result<Vec<u8>> {
        let (paths, datas, modes, cache) = &mut self.inputs;
        let mut manifest = Manifest::new(self.machine, false, false, false);
        manifest.automatic(true, false);
        let (&tag, records) = directives.split_first().context("missing C2 library query")?;
        if tag == b'K' {
            if let Some(cache) = &mut self.profile_cache {
                return cache.lookup(records);
            }
            return self.state.as_mut().context("unexpected LTCG fingerprint")?.candidate.unchanged(self.work, records);
        }
        if tag == b'P' {
            // Only selected native members need parsing. Batch all requests
            // at a given search depth for the out-of-process companion.
            let (requests, rest) = records.as_chunks::<12>();
            ensure!(rest.is_empty(), "invalid C2 member query");
            for record in requests {
                let [index, offset, size] =
                    std::array::from_fn(|i| u32::from_le_bytes(record.as_chunks::<4>().0[i]) as usize);
                if size == 0 {
                    let archive = paths.get(index).context("invalid thin input number")?;
                    let (path, bytes) =
                        self.thin.select((index, offset), archive, |p| mmap_input(self.par, self.context, p))?;
                    if bald_pe_msvc_inputs::manifest::gl(bytes, &mut Some(self.machine))? {
                        let slot = paths.len();
                        stage(self.external.as_deref(), slot, bytes, &Kind::Omit)?;
                        manifest.unit(slot, 0, bytes, true)?;
                        paths.push(path);
                        datas.push(bytes);
                        modes.push(super::InputMode::default());
                        self.kinds.push(Kind::Omit);
                    } else {
                        manifest.unit(index, offset, bytes, true)?;
                    }
                    continue;
                }
                let bytes = datas
                    .get(index)
                    .and_then(|d| d.get(offset..))
                    .and_then(|d| d.get(..size))
                    .context("invalid C2 native member range")?;
                ensure!(offset != 0 && bald_coff::is_coff(bytes), "C2 requested a non-native member");
                manifest.unit(index, offset, bytes, true)?;
            }
            return Ok(manifest.finish());
        }
        ensure!(tag == b'L', "invalid C2 library request");
        let size =
            usize::try_from(u64::from_le_bytes(records.get(..8).context("missing C2 directive size")?.try_into()?))?;
        let (added, names) = records[8..].split_at_checked(size).context("invalid C2 directive size")?;
        let mut optional = Vec::new();
        if !added.is_empty() {
            self.directives.extend_from_slice(added);
            let records = self.directives.split(|&b| b == 0).filter(|s| !s.is_empty());
            let command = bald_pe_driver_directives::object(self.machine, self.command)?;
            let requests = bald_pe_driver_directives::object_bytes(self.machine, records)?;
            let objects = [
                Arc::new(CoffObject::parse(bald_coff_types::SyntheticObject::CommandLine.name(), &command)?),
                Arc::new(CoffObject::parse("selected LTCG inputs", &requests)?),
            ];
            let mut pending = Vec::new();
            let mut requests = LibraryRequests::of(self.par, &objects);
            while let Some((path, _, mode)) =
                next_pe_default_library(&mut requests, cache, self.dirs, false, true, self.context.cache_recorder())?
            {
                cache.mark_inferred(&path);
                pending.push((path, mode != LibraryMode::Lazy));
            }
            // Resolve paths serially so suppressions, overrides and search
            // order are unchanged. Index the independent archives together,
            // then install them in order. Avoid rehashing older CRT indexes
            // every time a transitive default library appears.
            let context = self.context;
            let first = paths.len();
            let batch: Vec<Result<_>> = self
                .par
                .iter(&pending)
                .enumerate()
                .map_par(|par, (i, (path, whole))| {
                    let data = mmap_input(par, context, path)?;
                    let index =
                        (!*whole && is_archive(data)).then(|| Library::read(par, first + i, data)).transpose()?;
                    Ok((data, index))
                })
                .collect();
            let mut extra = Vec::new();
            for ((path, whole), result) in pending.into_iter().zip(batch) {
                let (mut data, index) = result.with_context(|| format!("reading {} for MSVC LTCG", path.display()))?;
                if thin::is_thin(data) {
                    let load = |p: &Path| mmap_input(self.par, self.context, p);
                    if whole {
                        data = self.context.storage().retain(thin::whole(&path, data, load)?).as_slice();
                    } else {
                        extra.extend(self.thin.register(paths.len(), &path, data, load)?);
                    }
                }
                let kind = if let Some(library) = index {
                    // Send matching index entries as candidates. The
                    // backend decides which remain lazy after selection.
                    optional
                        .extend(self.optional.iter().map(String::as_bytes).filter(|n| library.owners.contains_key(n)));
                    if !self.globs.is_empty() {
                        optional.extend(
                            library
                                .symbols
                                .iter()
                                .map(|&(name, _)| name)
                                .filter(|n| self.globs.iter().any(|p| p.matches(n))),
                        );
                    }
                    self.index.libraries.push(library);
                    Kind::Native
                } else {
                    let kind = classify(data, &mut Some(self.machine))
                        .with_context(|| format!("reading {} for MSVC LTCG", path.display()))?;
                    manifest.input(paths.len(), data, whole)?;
                    stage(self.external.as_deref(), paths.len(), data, &kind)?;
                    kind
                };
                paths.push(path);
                datas.push(data);
                modes.push(super::InputMode { whole, ..Default::default() });
                self.kinds.push(kind);
            }
            if !extra.is_empty() {
                let groups =
                    super::lazy_index(self.context, self.work, self.machine, extra.iter().map(|&(_, data)| data))?;
                let mut index = groups.as_slice();
                for (path, data) in extra {
                    bald_pe_msvc_inputs::manifest::gl(data, &mut Some(self.machine))?;
                    let slot = paths.len();
                    stage(self.external.as_deref(), slot, data, &Kind::Omit)?;
                    manifest.lazy(slot, data, &mut index)?;
                    paths.push(path);
                    datas.push(data);
                    modes.push(super::InputMode { lazy: true, ..Default::default() });
                    self.kinds.push(Kind::Omit);
                }
                ensure!(index.is_empty(), "trailing /GL symbol index records");
            }
        }
        for name in names.split(|&b| b == 0).filter(|s| !s.is_empty()).chain(optional) {
            let Some((lib, first)) = self.index.libraries.iter_mut().find_map(|lib| {
                let &first = lib.owners.get(name)?;
                Some((lib, first))
            }) else {
                continue;
            };
            let slot = lib.slot;
            // Send the index entry for the startup archive's own DllMain
            // along with its startup. Both remain lazy until referenced.
            let callback = bald_c2_inputs::dll_callback(name).and_then(|callback| lib.owners.get(callback).copied());
            for first in std::iter::once(first).chain(callback) {
                let offset = lib.symbols[first].1;
                if !lib.sent.insert(offset) {
                    continue;
                }
                match lib.members.get(offset).context("missing C2 library member")?.0 {
                    Member::Thin(_) => manifest.thin(slot, offset)?,
                    Member::Meta => anyhow::bail!("unsupported C2 library member"),
                    Member::Coff(bytes) | Member::Import(bytes) => {
                        let data = datas[slot];
                        if matches!(self.kinds[slot], Kind::Native) && bald_coff_archive::is_msvc_gl(bytes) {
                            // Partition only libraries that supply IR. The normal
                            // native extraction pass still receives the other members.
                            self.kinds[slot] = classify(data, &mut Some(self.machine))?;
                            stage(self.external.as_deref(), slot, data, &self.kinds[slot])?;
                        }
                        let start = bytes.as_ptr() as usize - data.as_ptr() as usize;
                        manifest.unit(slot, start, bytes, false)?;
                    }
                }
                for &(definition, _) in lib.symbols[first..].iter().take_while(|s| s.1 == offset) {
                    manifest.definition(definition)?;
                }
            }
        }
        Ok(manifest.finish())
    }
}
