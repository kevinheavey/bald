//! Resolve selected /DEFAULTLIB directives while the compiler still has
//! the original IR. Reuse the driver's overlay, suppression and path cache.
use super::{Inputs, Kind, Manifest, classify, is_archive};
use anyhow::{Context, Result, ensure};
use bald_c2_inputs::resolver::{Originals, Resolver};
use bald_coff::CoffObject;
use bald_coff_archive::{Archive, Member, Members, SymbolIndex};
use bald_input_load::{InputContext, mmap_input};
use bald_pe_driver_paths::{LibraryMode, next_pe_default_library};
use rustc_hash::{FxHashMap, FxHashSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

pub(super) struct Search<'v, 'a> {
    pub par: &'v bald_par::Par,
    pub context: &'v InputContext<'a>,
    pub dirs: &'v [PathBuf],
    pub machine: u16,
    pub external: Option<PathBuf>,
    pub command: &'v [String],
    pub directives: Vec<u8>,
    pub index: Index<'a>,
    pub inputs: Inputs<'v, 'a>,
    pub kinds: &'v mut Vec<Kind>,
}

struct Library<'a> {
    slot: usize,
    members: Members<'a>,
    symbols: SymbolIndex<'a>,
    sent: FxHashSet<u64>,
}

#[derive(Default)]
pub(super) struct Index<'a> {
    owners: FxHashMap<&'a [u8], (usize, usize)>,
    libraries: Vec<Library<'a>>,
}

impl<'a> Index<'a> {
    fn add(&mut self, par: &bald_par::Par, slot: usize, data: &'a [u8]) -> Result<()> {
        let (mut symbols, _, members) = Archive::parse_index(par, data)?;
        // Keep each member's names together without allocating a vector per
        // member. The first linker member is normally already in this order.
        if !symbols.is_sorted_by_key(|s| s.1) {
            symbols.sort_by_key(|s| s.1);
        }
        let mut first = 0;
        self.owners.reserve(symbols.len());
        for (i, &(name, offset)) in symbols.iter().enumerate() {
            if symbols[first].1 != offset {
                first = i;
            }
            self.owners.entry(name).or_insert((self.libraries.len(), first));
        }
        self.libraries.push(Library { slot, members, symbols, sent: FxHashSet::default() });
        Ok(())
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
        manifest.automatic(true);
        let (&tag, records) = directives.split_first().context("missing C2 library query")?;
        if tag == b'P' {
            // Only selected native members need parsing. Batch all requests
            // at a given search depth for the out-of-process companion.
            let (requests, rest) = records.as_chunks::<12>();
            ensure!(rest.is_empty(), "invalid C2 member query");
            for record in requests {
                let [index, offset, size] =
                    std::array::from_fn(|i| u32::from_le_bytes(record.as_chunks::<4>().0[i]) as usize);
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
        if !added.is_empty() {
            self.directives.extend_from_slice(added);
            let records = self.directives.split(|&b| b == 0).filter(|s| !s.is_empty());
            let command = bald_pe_driver_directives::object(self.machine, self.command)?;
            let requests = bald_pe_driver_directives::object_bytes(self.machine, records)?;
            let objects = [
                Arc::new(CoffObject::parse(bald_coff_types::SyntheticObject::CommandLine.name(), &command)?),
                Arc::new(CoffObject::parse("selected LTCG inputs", &requests)?),
            ];
            while let Some((path, _, mode)) = next_pe_default_library(
                self.par,
                &objects,
                cache,
                self.dirs,
                false,
                true,
                self.context.cache_recorder(),
            )? {
                let data = mmap_input(self.par, self.context, &path)?;
                let whole = mode != LibraryMode::Lazy;
                let kind = if !whole && is_archive(data) {
                    self.index.add(self.par, paths.len(), data)?;
                    Kind::Native
                } else {
                    let kind = classify(data, &mut Some(self.machine))
                        .with_context(|| format!("reading {} for MSVC LTCG", path.display()))?;
                    manifest.input(paths.len(), data, whole)?;
                    stage(self.external.as_deref(), paths.len(), data, &kind)?;
                    kind
                };
                cache.mark_inferred(&path);
                paths.push(path);
                datas.push(data);
                modes.push(super::InputMode { whole, ..Default::default() });
                self.kinds.push(kind);
            }
        }
        for name in names.split(|&b| b == 0).filter(|s| !s.is_empty()) {
            let Some(&(i, first)) = self.index.owners.get(name) else { continue };
            let lib = &mut self.index.libraries[i];
            let slot = lib.slot;
            // Send the index entry for the startup archive's own DllMain
            // along with its startup. Both remain lazy until referenced.
            let callback = bald_c2_inputs::dll_callback(name).and_then(|callback| {
                let offset = lib.symbols.iter().find(|s| s.0 == callback)?.1;
                Some(lib.symbols.partition_point(|s| s.1 < offset))
            });
            for first in std::iter::once(first).chain(callback) {
                let offset = lib.symbols[first].1;
                if !lib.sent.insert(offset) {
                    continue;
                }
                let (Member::Coff(bytes) | Member::Import(bytes), _) =
                    lib.members.get(offset).context("missing C2 library member")?
                else {
                    anyhow::bail!("unsupported C2 library member")
                };
                let data = datas[slot];
                if matches!(self.kinds[slot], Kind::Native) && bald_coff_archive::is_msvc_gl(bytes) {
                    // Partition only libraries that supply IR. The normal
                    // native extraction pass still receives the other members.
                    self.kinds[slot] = classify(data, &mut Some(self.machine))?;
                    stage(self.external.as_deref(), slot, data, &self.kinds[slot])?;
                }
                let start = bytes.as_ptr() as usize - data.as_ptr() as usize;
                manifest.unit(slot, start, bytes, false)?;
                for &(definition, _) in lib.symbols[first..].iter().take_while(|s| s.1 == offset) {
                    manifest.definition(definition)?;
                }
            }
        }
        Ok(manifest.finish())
    }
}
