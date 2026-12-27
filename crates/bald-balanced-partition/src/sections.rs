//! Shared temporal and compression ordering for ELF sections and Mach-O atoms.
use crate::numbering;
use anyhow::Result;
use bald_balanced_order_types::{BalancedOrder, Compression};
use bald_par::Par;
use rustc_hash::FxHashMap;
use std::io::Write as _;

struct Node<Id> {
    section: Id,
    code: bool,
    size: u64,
    group: Option<usize>,
    utilities: Vec<u32>,
    timestamp: Option<usize>,
    /// The node this one follows, being nearly the same.
    twin: Option<usize>,
}

/// A section whose bytes may determine its partition. A startup profile
/// can move code out of a compression group, so check both possibilities.
pub fn content_input(options: &BalancedOrder, code: bool, named_group: impl FnOnce() -> bool) -> bool {
    (code && (options.startup_compression || matches!(options.compression, Compression::Function | Compression::Both)))
        || (!code && matches!(options.compression, Compression::Data | Compression::Both))
        || (!options.sections.is_empty() && named_group())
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

/// Each movable section is one node. Several names may refer to it, and
/// several sections may share a profile name after compiler suffix removal.
pub struct Sections<'a, Id> {
    nodes: Vec<Node<Id>>,
    indices: FxHashMap<Id, usize>,
    names: FxHashMap<&'a [u8], Vec<usize>>,
}

impl<Id> Default for Sections<'_, Id> {
    fn default() -> Self {
        Self { nodes: Vec::new(), indices: FxHashMap::default(), names: FxHashMap::default() }
    }
}

impl<'a, Id: Copy + Eq + std::hash::Hash> Sections<'a, Id> {
    pub fn add(&mut self, section: Id, code: bool, size: u64, group: Option<usize>) {
        self.indices.entry(section).or_insert_with(|| {
            let index = self.nodes.len();
            self.nodes.push(Node { section, code, size, group, utilities: Vec::new(), timestamp: None, twin: None });
            index
        });
    }

    pub fn name(&mut self, section: Id, name: &'a [u8]) {
        if let Some(&index) = self.indices.get(&section) {
            self.names.entry(root(name)).or_default().push(index);
        }
    }

    /// Fetch bytes only for compression candidates. The caller decides how
    /// to report an empty startup profile for its linker personality.
    pub fn order<'b>(
        self,
        par: &Par,
        options: &BalancedOrder,
        bytes: impl Fn(Id) -> Result<&'b [u8]>,
        unmatched: impl FnOnce(),
    ) -> Result<Vec<Id>> {
        let Self { mut nodes, mut names, .. } = self;
        for indices in names.values_mut() {
            indices.sort_unstable();
            indices.dedup();
        }
        let mut next_utility = 0;
        if options.startup {
            for trace in options.traces.as_deref().unwrap_or_default() {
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
                        nodes[index].timestamp =
                            Some(nodes[index].timestamp.map_or(timestamp, |old| old.min(timestamp)));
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
        if options.startup && startup.is_empty() {
            unmatched();
        }
        let compression = options.compression;
        let mut custom = std::collections::BTreeMap::<_, Vec<usize>>::new();
        let mut functions = Vec::new();
        let mut data = Vec::new();
        for (i, node) in nodes.iter().enumerate() {
            if node.timestamp.is_some() {
                continue;
            }
            if let Some(index) = node.group {
                custom.entry(options.sections[index].key()).or_default().push(i);
            } else if node.code && matches!(compression, Compression::Function | Compression::Both) {
                functions.push(i);
            } else if !node.code && matches!(compression, Compression::Data | Compression::Both) {
                data.push(i);
            }
        }
        if options.startup_compression {
            compression_utilities(par, &bytes, &mut nodes, &startup, false, &mut next_utility)?;
        }
        let groups = custom.values().chain([&functions, &data]);
        for group in groups.clone() {
            compression_utilities(par, &bytes, &mut nodes, group, true, &mut next_utility)?;
        }
        if options.verbose {
            let _ = writeln!(
                std::io::stderr(),
                "bald: balanced section ordering: {} startup, {} function-compression, {} data-compression sections; {} utilities{}",
                startup.len(),
                functions.len(),
                data.len(),
                next_utility,
                if custom.is_empty() { String::new() } else { format!(", {} section groups", custom.len()) }
            );
        }
        let mut result = Vec::new();
        for group in std::iter::once(&startup).chain(groups) {
            let mut followers = FxHashMap::<usize, Vec<usize>>::default();
            let mut leaders = Vec::with_capacity(group.len());
            for &node in group {
                match nodes[node].twin {
                    Some(twin) => followers.entry(twin).or_default().push(node),
                    None => leaders.push(node),
                }
            }
            let utilities = leaders.iter().map(|&node| std::mem::take(&mut nodes[node].utilities)).collect();
            for leader in crate::order(par, utilities) {
                let leader = leaders[leader];
                result.push(nodes[leader].section);
                result.extend(followers.get(&leader).into_iter().flatten().map(|&node| nodes[node].section));
            }
        }
        Ok(result)
    }
}
fn compression_utilities<'a, Id: Copy>(
    par: &Par,
    bytes: &impl Fn(Id) -> Result<&'a [u8]>,
    nodes: &mut [Node<Id>],
    group: &[usize],
    pair: bool,
    next: &mut u32,
) -> Result<()> {
    let sections = group.iter().map(|&index| bytes(nodes[index].section)).collect::<Result<Vec<_>>>()?;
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
