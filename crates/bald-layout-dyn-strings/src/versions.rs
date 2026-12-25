use anyhow::{Context, Result};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

use bald_elf_types::{VER_FLG_BASE, VER_NDX_GLOBAL, VER_NDX_LOCAL};
use bald_input_types::{DsoId, GlobalId};
use bald_layout_dyn_select::EffectiveDynamic;
use bald_layout_types::{CopyAlias, DynStringOffset, VerDef, VerNeed};
use bald_resolve_types::Resolution;
use bald_version_script::{ExportNodes, VersionScript};

use crate::base::dynamic_metadata;
use crate::needs::{self, validate_version_count};
use crate::own::{Own, node_number};

const VER_FLG_WEAK: u16 = 2;

pub struct Definitions {
    pub exports: Vec<GlobalId>,
    pub records: Vec<VerDef>,
    /// Each version-script node's version index.
    node_versions: Vec<u16>,
    /// `.symver` bindings, which win over the script.
    pub explicit_versions: FxHashMap<GlobalId, u16>,
}

impl Definitions {
    /// The version an export is defined under, given the export-to-node map
    /// these definitions were built from.
    fn version(&self, export_node: &ExportNodes, global: GlobalId) -> u16 {
        match self.explicit_versions.get(&global) {
            Some(&number) => number,
            None => node_number(&self.node_versions, export_node.get(global.index())),
        }
    }
}

pub fn build_definitions(
    dynstr: &mut Vec<u8>,
    script: Option<&VersionScript>,
    base_name: &str,
    exports: Vec<GlobalId>,
    explicit_versions: &FxHashMap<GlobalId, (Vec<u8>, bool)>,
    define_undeclared: bool,
) -> Result<Definitions> {
    let named_definition_count =
        script.into_iter().flat_map(|script| script.nodes().iter()).filter(|node| node.name.is_some()).count();
    validate_version_count(
        named_definition_count.checked_add(2).context("ELF version-definition count overflows usize")?,
    )?;
    let definition_names = script.filter(|script| script.has_named_version()).into_iter().flat_map(|script| {
        std::iter::once(base_name.len())
            .chain(script.nodes().iter().filter_map(|node| node.name.as_ref().map(|name| name.len())))
    });
    crate::base::validate_dynstr_growth(dynstr.len(), definition_names, "version definition")?;
    let mut own = Own::new();
    let mut node_versions = Vec::new();
    if let Some(script) = script {
        if script.has_named_version() {
            own.define_file(dynstr, base_name.as_bytes());
            let names = script.nodes().iter().map(|node| node.name.as_ref().map(|name| name.as_slice()));
            node_versions = own.define_nodes(dynstr, names, script.default_node());
            describe_nodes(&mut own, script, &node_versions, explicit_versions);
        } else {
            node_versions = vec![VER_NDX_GLOBAL; script.nodes().len()];
        }
    }
    if define_undeclared && !explicit_versions.is_empty() {
        define_undeclared_versions(dynstr, base_name, explicit_versions, &mut own)?;
    }
    // Explicit `.symver` wins over the version-script node.
    let mut explicit = FxHashMap::default();
    for (&global_index, (version, default)) in explicit_versions {
        if let Some(number) = own.explicit(version.as_slice(), *default) {
            explicit.insert(global_index, number);
        }
    }
    Ok(Definitions { exports, records: own.records, node_versions, explicit_versions: explicit })
}

fn describe_nodes<'a>(
    own: &mut Own<&'a [u8]>,
    script: &'a VersionScript,
    numbers: &[u16],
    explicit_versions: &FxHashMap<GlobalId, (Vec<u8>, bool)>,
) {
    let used_versions = std::cell::OnceCell::<FxHashSet<&[u8]>>::new();
    for (index, node) in script.nodes().iter().enumerate() {
        let Some(name) = node.name() else {
            continue;
        };
        let unused_empty = !script.lld()
            && script.default_node() != Some(index)
            && node.patterns(false, false).is_empty()
            && node.patterns(false, true).is_empty()
            && node.patterns(true, false).is_empty()
            && node.patterns(true, true).is_empty()
            && !used_versions
                .get_or_init(|| explicit_versions.values().map(|(name, _)| name.as_slice()).collect())
                .contains(name.as_ref() as &[u8]);
        // LLD accepts dependencies for script validation but
        // does not serialize them into version definitions.
        let parents = node.parents.iter().filter(|_| !script.lld()).rev().map(|parent| parent.as_slice());
        own.describe(numbers[index], if unused_empty { VER_FLG_WEAK } else { 0 }, parents);
    }
}

/// GNU marks pattern-free nodes weak until an actual definition's .symver
/// uses them. Hidden definitions count too, independently of dynamic exports.
/// Ordinary version scripts allocate no map and never traverse `names`.
pub fn mark_empty_definitions<'a>(
    definitions: &mut Definitions,
    script: &VersionScript,
    names: impl IntoIterator<Item = &'a [u8]>,
) {
    if script.lld() {
        return;
    }
    let mut unused: FxHashMap<&[u8], usize> = FxHashMap::default();
    let mut record = 1;
    for (index, node) in script.nodes().iter().enumerate() {
        let Some(name) = node.name() else { continue };
        if script.default_node() != Some(index)
            && [
                node.patterns(false, false),
                node.patterns(false, true),
                node.patterns(true, false),
                node.patterns(true, true),
            ]
            .iter()
            .all(|patterns| patterns.is_empty())
        {
            definitions.records[record].flags |= 2; // VER_FLG_WEAK
            unused.insert(name.as_ref(), record);
        }
        record += 1;
    }
    if unused.is_empty() {
        return;
    }
    for name in names {
        if let Some(at) = name.iter().position(|&byte| byte == b'@') {
            let version = name[at + 1..].strip_prefix(b"@").unwrap_or(&name[at + 1..]);
            if let Some(record) = unused.remove(version) {
                definitions.records[record].flags &= !2;
                if unused.is_empty() {
                    break;
                }
            }
        }
    }
}

/// COPY records stay in provider order until their version indices have been assigned.
///
/// ```compile_fail,E0616
/// use bald_layout_dyn_strings::versions::Aliases;
/// fn reorder(aliases: &mut Aliases<'_>) {
///     aliases.versions.swap(0, 1);
/// }
/// ```
pub struct Aliases<'link> {
    records: Vec<CopyAlias>,
    versions: Vec<Option<(DsoId, &'link [u8])>>,
}

impl<'link> Aliases<'link> {
    #[inline]
    pub fn with_capacity(capacity: usize) -> Self {
        Self { records: Vec::with_capacity(capacity), versions: Vec::with_capacity(capacity) }
    }

    #[inline]
    pub fn push(&mut self, record: CopyAlias, version: Option<(DsoId, &'link [u8])>) {
        self.records.push(record);
        self.versions.push(version);
    }

    pub fn len(&self) -> usize {
        self.records.len()
    }

    pub fn is_empty(&self) -> bool {
        self.records.is_empty()
    }

    fn filter_providers(&mut self, keep: impl Fn(DsoId) -> bool) {
        for version in &mut self.versions {
            if version.is_some_and(|(dso, _)| !keep(dso)) {
                *version = None;
            }
        }
    }
}

pub struct Requirements {
    pub copy_aliases: Vec<CopyAlias>,
    pub symbols: Vec<u16>,
    pub needed: Vec<VerNeed>,
}

pub struct RequirementInputs<'a, 'link> {
    pub lld: bool,
    pub needed_names: &'a [DynStringOffset],
    pub dynsyms: &'a [GlobalId],
    pub verdefs: &'a [VerDef],
    pub definitions: &'a Definitions,
    pub export_node: &'a ExportNodes,
    pub aliases: Aliases<'link>,
    /// `-z pack-relative-relocs`: require GLIBC_ABI_DT_RELR of the libc
    /// already required, whether or not that libc defines it.
    pub relr_glibc: bool,
    /// `-z mark-plt`: require GLIBC_2.36 of the libc already required.
    pub mark_plt: bool,
}

pub fn build_requirements<'link>(
    par: &bald_par::Par,
    dynstr: &mut Vec<u8>,
    dsos: &[bald_dynamic::SharedObject<'link>],
    resolution: &Resolution<'link>,
    effective: &FxHashMap<GlobalId, EffectiveDynamic>,
    inputs: RequirementInputs<'_, 'link>,
) -> Result<Requirements> {
    let mut aliases = inputs.aliases;
    if !inputs.lld {
        aliases.filter_providers(|dso| !(dsos[dso.index()].indirect || dsos[dso.index()].copied_dependency));
    }
    // The version a dynamic symbol's providing DSO defines it under.
    let provider_version = |global_index: GlobalId, metadata: Option<EffectiveDynamic>| {
        let metadata = metadata?;
        let dso = metadata.source.dso()?;
        let provider = &dsos[dso.index()];
        if !inputs.lld && (provider.indirect || provider.copied_dependency) {
            return None;
        }
        provider
            .definition(resolution.globals[global_index.index()].name())
            .and_then(|symbol| symbol.version)
            .map(|version| (dso, version))
    };
    // Each symbol's provider (a cold DSO table probe) or export version,
    // found once and in parallel.
    let provided: Vec<Result<(DsoId, &'link [u8]), u16>> = {
        par.iter(inputs.dynsyms)
            .map(|&global_index| {
                let metadata = dynamic_metadata(global_index, resolution, effective);
                provider_version(global_index, metadata).ok_or_else(|| {
                    if inputs.lld && metadata.is_some_and(|metadata| metadata.source.dso().is_none()) {
                        VER_NDX_LOCAL
                    } else {
                        inputs.definitions.version(inputs.export_node, global_index)
                    }
                })
            })
            .collect()
    };
    let named_definition_count =
        inputs.verdefs.iter().filter(|definition| definition.flags & VER_FLG_BASE == 0).count();
    // Verdef and verneed share one index space. Named definitions occupy the
    // first indices after the base version.
    let (mut symbols, needed) = needs::assign(
        dynstr,
        dsos,
        inputs.needed_names,
        named_definition_count as u16,
        &needs::Uses {
            lld: inputs.lld,
            provided: &provided,
            dynsyms: inputs.dynsyms,
            globals: &resolution.globals,
            aliases: &aliases.versions,
            features: needs::features(inputs.relr_glibc, inputs.mark_plt),
        },
    )?;
    if needed.is_empty() && inputs.verdefs.is_empty() {
        symbols.clear();
    }
    Ok(Requirements { copy_aliases: aliases.records, symbols, needed })
}

/// GNU ld defines a version an executable's `.symver` names when no script
/// node declares it, after the script's, with the base record if there is
/// none yet; first-defined global first.
#[cold]
#[inline(never)]
fn define_undeclared_versions<'a>(
    dynstr: &mut Vec<u8>,
    base_name: &str,
    explicit_versions: &'a FxHashMap<GlobalId, (Vec<u8>, bool)>,
    own: &mut Own<&'a [u8]>,
) -> Result<()> {
    let mut undeclared: Vec<(GlobalId, &[u8])> = explicit_versions
        .iter()
        .filter(|(_, (version, _))| !version.is_empty() && !own.is_defined(version.as_slice()))
        .map(|(&global, (version, _))| (global, version.as_slice()))
        .collect();
    undeclared.sort_unstable();
    let mut names: Vec<&[u8]> = Vec::new();
    let mut seen = FxHashSet::default();
    for (_, version) in undeclared {
        // Keep first-global order without searching all earlier version names.
        // Adjacent repetitions (including the one-version case) need no hash.
        if names.last() != Some(&version) && seen.insert(version) {
            names.push(version);
        }
    }
    if names.is_empty() {
        return Ok(());
    }
    validate_version_count(own.records.len().max(1) + names.len() + 1)?;
    let base = own.records.is_empty().then_some(base_name.len());
    crate::base::validate_dynstr_growth(
        dynstr.len(),
        base.into_iter().chain(names.iter().map(|name| name.len())),
        "version definition",
    )?;
    if own.records.is_empty() {
        own.define_file(dynstr, base_name.as_bytes());
    }
    own.define_all(dynstr, &names);
    Ok(())
}

#[test]
fn copy_aliases_keep_provider_identity_through_version_assignment() {
    use bald_input_types::DynamicSymbolId;
    use bald_layout_types::CopyRelocationId;
    for reversed in [false, true] {
        let first = DsoId::from_u32(u32::from(reversed));
        let second = DsoId::from_u32(u32::from(!reversed));
        let shared = b"V".as_slice();
        for omit_second in [false, true] {
            let providers = [Some((first, shared)), None, Some((second, shared)), Some((first, shared))];
            let mut aliases = Aliases::with_capacity(providers.len());
            for (i, version) in providers.into_iter().enumerate() {
                aliases.push(
                    CopyAlias {
                        name: DynStringOffset::from_usize_unchecked(i + 1),
                        copy: CopyRelocationId::from_usize_unchecked(i),
                        index: DynamicSymbolId::from_u32(0),
                        sym_type: bald_elf_types::STT_OBJECT,
                        weak: i == 1,
                        copy_record: false,
                        size: 4,
                    },
                    version,
                );
            }
            let storage = (aliases.records.as_ptr(), aliases.versions.as_ptr());
            aliases.filter_providers(|id| !omit_second || id != second);
            assert_eq!(storage.1, aliases.versions.as_ptr());
            let mut symbols = vec![VER_NDX_LOCAL];
            let mut dynstr = Vec::new();
            let mut needs = needs::Needs::after_definitions(2);
            needs::number_aliases(&mut dynstr, &mut needs, &aliases.versions, &mut symbols).unwrap();
            let records = aliases.records;
            let versions: Vec<_> = needs.list.iter().map(|need| (need.version.0, need.record.index)).collect();
            assert_eq!(storage.0, records.as_ptr());
            assert_eq!(symbols, [0, 2, 1, if omit_second { 1 } else { 3 }, 2]);
            assert_eq!(versions, [(first, 2), (second, 3)][..if omit_second { 1 } else { 2 }]);
            for (i, record) in records.iter().enumerate() {
                assert_eq!(record.copy.index(), i);
                assert_eq!(record.weak, i == 1);
            }
        }
    }
}

#[test]
fn version_probe_explicit_and_script_ordinals() {
    let id = GlobalId::from_usize_unchecked;
    for lld in [false, true] {
        let script = VersionScript::parse_with("V1 {}; V2 {} V1;", lld).unwrap();
        let mut nodes = ExportNodes::default();
        for i in 0..6 {
            nodes.insert(7, i, 1);
        }
        let explicit = FxHashMap::from_iter([
            (id(0), (b"V1".to_vec(), false)),
            (id(1), (b"V1".to_vec(), true)),
            (id(2), (Vec::new(), false)),
            (id(3), (Vec::new(), true)),
            (id(4), (b"missing".to_vec(), false)),
        ]);
        let mut names = vec![0];
        let defs = build_definitions(&mut names, Some(&script), "lib.so", vec![], &explicit, false).unwrap();
        assert_eq!(names, b"\0lib.so\0V1\0V2\0");
        assert_eq!(defs.records.iter().map(|v| v.ndx).collect::<Vec<_>>(), [1, 2, 3]);
        let result: Vec<_> = (0..7).map(|i| defs.version(&nodes, id(i))).collect();
        assert_eq!(result, [0x8002, 2, 0x8001, 3, 3, 3, 1]);
    }
}

#[test]
fn version_probe_intern_and_promote() {
    for n in [0, 1, 2, 32767, 32768, 32769, usize::MAX] {
        assert_eq!(validate_version_count(n).is_ok(), n <= 32768);
    }
    // All length-four histories over two providers, two names and both strengths.
    for mut history in 0..4096 {
        let mut dynstr = vec![0];
        let mut needs = needs::Needs::after_definitions(32764);
        let mut keys = Vec::new();
        let mut strong = [false; 4];
        for _ in 0..4 {
            let key = history % 4;
            let weak = history & 4 != 0;
            history /= 8;
            let provider = DsoId::from_usize_unchecked(key / 2);
            let name: &[u8] = [b"A", b"B"][key % 2];
            strong[key] |= !weak;
            if !keys.contains(&key) {
                keys.push(key);
            }
            let index = needs.number(&mut dynstr, (provider, name), weak).unwrap();
            let rank = keys.iter().position(|&k| k == key).unwrap();
            assert_eq!(index as usize, 32764 + rank);
            assert_eq!(needs.list.len(), keys.len());
            assert_eq!(dynstr.len(), 1 + 2 * keys.len());
            for (i, &k) in keys.iter().enumerate() {
                let dso = DsoId::from_usize_unchecked(k / 2);
                assert_eq!(needs.list[i].version.0, dso);
                let aux = &needs.list[i].record;
                assert_eq!(aux.index as usize, 32764 + i);
                assert_eq!(aux.flags, if strong[k] { 0 } else { 2 });
                assert_eq!(aux.name.index(), 1 + i * 2);
                let expected = b'A' + (k % 2) as u8;
                assert_eq!(&dynstr[1 + i * 2..3 + i * 2], [expected, 0]);
                assert_eq!(aux.hash, u32::from(expected));
            }
        }
    }
}
