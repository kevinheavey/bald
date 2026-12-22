mod features;
mod numbering;
pub mod placement;

use anyhow::Result;
use bald_balanced_order_types::{BalancedOrder, Compression};
use bald_elf_types::{SHF_EXECINSTR, STT_SECTION};
use bald_input_types::{FileRef, InputSectionId, InputSymbolId};
use bald_layout_merge_types::OutputSection;
use bald_layout_placement::Placement;
use bald_par::Par;
use bald_resolve_types::{Definition, Resolution};
use rustc_hash::FxHashMap;
use std::io::Write as _;

pub struct Input<'a, 'link> {
    pub files: &'a [FileRef<'link>],
    pub resolution: &'a Resolution<'link>,
    pub placements: &'a [&'link mut [Placement]],
    pub outsecs: &'a [OutputSection],
    pub options: &'a BalancedOrder,
    pub diagnostics: &'a bald_args_diagnostics::Diagnostics,
}

struct Node {
    section: InputSectionId,
    code: bool,
    size: u64,
    utilities: Vec<u32>,
    timestamp: Option<usize>,
    /// The node this one follows, being nearly the same.
    twin: Option<usize>,
}

fn root(name: &[u8]) -> &[u8] {
    let name = name.strip_suffix(b".Tgm").unwrap_or(name);
    let name = name.windows(6).rposition(|s| s == b".llvm.").map_or(name, |p| &name[..p]);
    name.windows(8).rposition(|s| s == b".__uniq.").map_or(name, |p| &name[..p])
}

fn profile_name(name: &[u8]) -> &[u8] {
    let name = name
        .iter()
        .position(|&c| c == b';')
        .or_else(|| name.iter().position(|&c| c == b':'))
        .map_or(name, |p| &name[p + 1..]);
    root(name)
}

fn utility(next: &mut u32) -> Result<u32> {
    *next = next.checked_add(1).ok_or_else(|| anyhow::anyhow!("too many section-ordering utilities"))?;
    Ok(*next)
}

pub fn order(par: &Par, input: Input<'_, '_>) -> Result<Vec<InputSectionId>> {
    let mut nodes = Vec::<Node>::new();
    let mut sections = FxHashMap::default();
    // Input symbol bytes outlive the index; aliases need no owned key copy.
    let mut names = FxHashMap::<&[u8], Vec<usize>>::default();
    for (fi, file) in input.files.iter().enumerate() {
        for (si, symbol) in file.symbols.iter().enumerate() {
            if symbol.sym_type() == STT_SECTION || file.sym_name(symbol).is_empty() {
                continue;
            }
            if si >= file.first_global {
                let global = input.resolution.file_globals[fi][si - file.first_global];
                let this = InputSymbolId::from_usize_unchecked(fi, si);
                if !matches!(input.resolution.globals[global.index()].def,
                    Definition::Section(origin) if origin == this)
                {
                    continue;
                }
            }
            let Some(section) = file.sym_real_section(si) else {
                continue;
            };
            let id = InputSectionId::from_usize_unchecked(fi, section.index());
            let header = &file.sections[section.index()];
            let Some(out) = input.placements[fi][section.index()].out_sec.output_section() else {
                continue;
            };
            if !placement::movable(file, section.index(), &input.outsecs[out]) {
                continue;
            }
            let index = *sections.entry(id).or_insert_with(|| {
                let index = nodes.len();
                nodes.push(Node {
                    section: id,
                    code: header.sh_flags & SHF_EXECINSTR != 0,
                    size: header.sh_size,
                    utilities: Vec::new(),
                    timestamp: None,
                    twin: None,
                });
                index
            });
            names.entry(root(file.sym_name(symbol))).or_default().push(index);
        }
    }
    for indices in names.values_mut() {
        indices.sort_unstable();
        indices.dedup();
    }
    let mut next_utility = 0;
    if input.options.startup {
        for trace in input.options.traces.as_deref().unwrap_or_default() {
            let mut first = FxHashMap::default();
            let (mut size, mut cutoff_size, mut cutoff_time) = (0u64, 1u64, 1usize);
            for (timestamp, name) in trace.iter().enumerate() {
                let Some(indices) = names.get(profile_name(name)) else {
                    continue;
                };
                let Some(&representative) = indices.iter().find(|&&i| nodes[i].code) else {
                    continue;
                };
                size = size.saturating_add(nodes[representative].size);
                if timestamp >= cutoff_time || size >= cutoff_size {
                    utility(&mut next_utility)?;
                    cutoff_size = size.saturating_mul(2);
                    cutoff_time = cutoff_time.saturating_mul(2);
                }
                for &index in indices {
                    if !nodes[index].code {
                        continue;
                    }
                    nodes[index].timestamp = Some(nodes[index].timestamp.map_or(timestamp, |old| old.min(timestamp)));
                    first.entry(index).or_insert(next_utility);
                }
            }
            for (index, first) in first {
                nodes[index].utilities.extend(first..=next_utility);
            }
            utility(&mut next_utility)?;
        }
    }
    let mut startup: Vec<_> = (0..nodes.len()).filter(|&i| nodes[i].timestamp.is_some()).collect();
    startup.sort_by_key(|&i| (nodes[i].timestamp, i));
    if input.options.startup && startup.is_empty() {
        input.diagnostics.warn(format_args!("temporal profile matches no live functions"));
    }
    let compression = input.options.compression;
    let functions: Vec<_> = (0..nodes.len())
        .filter(|&i| {
            nodes[i].timestamp.is_none()
                && nodes[i].code
                && matches!(compression, Compression::Function | Compression::Both)
        })
        .collect();
    let data: Vec<_> = (0..nodes.len())
        .filter(|&i| !nodes[i].code && matches!(compression, Compression::Data | Compression::Both))
        .collect();
    if input.options.startup_compression {
        compression_utilities(par, input.files, &mut nodes, &startup, false, &mut next_utility)?;
    }
    compression_utilities(par, input.files, &mut nodes, &functions, true, &mut next_utility)?;
    compression_utilities(par, input.files, &mut nodes, &data, true, &mut next_utility)?;
    if input.options.verbose {
        let _ = writeln!(
            std::io::stderr(),
            "bald: balanced section ordering: {} startup, {} function-compression, {} data-compression sections; {} utilities",
            startup.len(),
            functions.len(),
            data.len(),
            next_utility
        );
    }
    let mut result = Vec::new();
    for group in [&startup, &functions, &data] {
        let mut followers = FxHashMap::<usize, Vec<usize>>::default();
        let mut leaders = Vec::with_capacity(group.len());
        for &node in group {
            match nodes[node].twin {
                Some(twin) => followers.entry(twin).or_default().push(node),
                None => leaders.push(node),
            }
        }
        let utilities = leaders.iter().map(|&node| std::mem::take(&mut nodes[node].utilities)).collect();
        for leader in bald_balanced_partition::order(par, utilities) {
            let leader = leaders[leader];
            result.push(nodes[leader].section);
            result.extend(followers.get(&leader).into_iter().flatten().map(|&node| nodes[node].section));
        }
    }
    Ok(result)
}

fn compression_utilities(
    par: &Par,
    files: &[FileRef],
    nodes: &mut [Node],
    group: &[usize],
    pair: bool,
    next: &mut u32,
) -> Result<()> {
    let sections = group
        .iter()
        .map(|&index| {
            let id = nodes[index].section;
            files[id.file().index()].section_bytes(id.section().index())
        })
        .collect::<Result<Vec<_>>>()?;
    let numbered = numbering::utilities(par, &sections, pair, next)?;
    for ((&index, utilities), twin) in group.iter().zip(numbered.lists).zip(numbered.twins) {
        // A traced section already has the utilities of its traces.
        nodes[index].utilities.extend(utilities);
        nodes[index].twin = twin.map(|twin| group[twin as usize]);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::profile_name;

    #[test]
    fn profile_prefix_and_compiler_suffixes() {
        assert_eq!(profile_name(b"C:\\src\\file.cc;foo.llvm.123"), b"foo");
        assert_eq!(profile_name(b"file.cc:foo.__uniq.456"), b"foo");
        assert_eq!(profile_name(b"foo.Tgm"), b"foo");
    }
}
