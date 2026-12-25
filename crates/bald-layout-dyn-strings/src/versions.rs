use anyhow::Result;
use rustc_hash::{FxHashMap, FxHashSet};

use bald_elf_types::VER_NDX_GLOBAL;
use bald_input_types::{DsoId, GlobalId};
use bald_layout_dyn_select::EffectiveDynamic;
use bald_layout_types::{CopyAlias, DynStringOffset, VerDef, VerNeed};
use bald_resolve_types::Resolution;
use bald_version_script::{ExportNodes, VersionScript};

use crate::needs;
use crate::own::Own;
use crate::symbols::Symbols;

const VER_FLG_WEAK: u16 = 2;

pub struct Definitions {
    pub exports: Vec<GlobalId>,
    pub records: Vec<VerDef>,
    /// Each version-script node's version index.
    pub(crate) node_versions: Vec<u16>,
    /// `.symver` bindings, which win over the script.
    pub explicit_versions: FxHashMap<GlobalId, u16>,
}

pub fn build_definitions(
    dynstr: &mut Vec<u8>,
    script: Option<&VersionScript>,
    base_name: &str,
    exports: Vec<GlobalId>,
    explicit_versions: &FxHashMap<GlobalId, (Vec<u8>, bool)>,
    define_undeclared: bool,
) -> Result<Definitions> {
    let mut own = Own::new();
    let node_versions = match script {
        Some(script) => define_nodes(dynstr, script, base_name, explicit_versions, &mut own)?,
        None => Vec::new(),
    };
    if define_undeclared {
        define_undeclared_versions(dynstr, base_name, explicit_versions, &mut own)?;
    }
    let explicit_versions = explicit_numbers(&own, explicit_versions);
    Ok(Definitions { exports, records: own.records, node_versions, explicit_versions })
}

/// The versions of the script. Each node gets a number.
fn define_nodes<'a>(
    dynstr: &mut Vec<u8>,
    script: &'a VersionScript,
    base_name: &str,
    explicit_versions: &FxHashMap<GlobalId, (Vec<u8>, bool)>,
    own: &mut Own<&'a [u8]>,
) -> Result<Vec<u16>> {
    if !script.has_named_version() {
        return Ok(vec![VER_NDX_GLOBAL; script.nodes().len()]);
    }
    own.define_file(dynstr, base_name.as_bytes())?;
    let names = script.nodes().iter().map(|node| node.name.as_ref().map(|name| name.as_slice()));
    let numbers = own.define_nodes(dynstr, names, script.default_node())?;
    describe_nodes(own, script, &numbers, &node_flags(script, explicit_versions));
    Ok(numbers)
}

/// Explicit `.symver` wins over the version-script node.
fn explicit_numbers(
    own: &Own<&[u8]>,
    explicit_versions: &FxHashMap<GlobalId, (Vec<u8>, bool)>,
) -> FxHashMap<GlobalId, u16> {
    let mut explicit = FxHashMap::default();
    for (&global, (version, default)) in explicit_versions {
        if let Some(number) = own.explicit(version.as_slice(), *default) {
            explicit.insert(global, number);
        }
    }
    explicit
}

fn describe_nodes<'a>(own: &mut Own<&'a [u8]>, script: &'a VersionScript, numbers: &[u16], flags: &[u16]) {
    for (index, node) in script.nodes().iter().enumerate() {
        if node.name.is_some() {
            // LLD accepts dependencies for script validation but
            // does not serialize them into version definitions.
            let parents = if script.lld() { &node.parents[..0] } else { &node.parents[..] };
            own.describe(numbers[index], flags[index], parents.iter().rev().map(|parent| parent.as_slice()));
        }
    }
}

/// GNU ld marks a version weak if its node has no patterns and no `.symver` names it.
fn node_flags(script: &VersionScript, explicit_versions: &FxHashMap<GlobalId, (Vec<u8>, bool)>) -> Vec<u16> {
    let mut flags = vec![0; script.nodes().len()];
    if script.lld() {
        return flags;
    }
    let used_versions = std::cell::OnceCell::<FxHashSet<&[u8]>>::new();
    for (index, node) in script.nodes().iter().enumerate() {
        let Some(name) = node.name() else {
            continue;
        };
        let empty = script.default_node() != Some(index)
            && node.patterns(false, false).is_empty()
            && node.patterns(false, true).is_empty()
            && node.patterns(true, false).is_empty()
            && node.patterns(true, true).is_empty();
        if empty
            && !used_versions
                .get_or_init(|| explicit_versions.values().map(|(name, _)| name.as_slice()).collect())
                .contains(name.as_ref() as &[u8])
        {
            flags[index] = VER_FLG_WEAK;
        }
    }
    flags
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

    /// Forgets the versions of the other libraries.
    fn filter_providers<T>(&mut self, dsos: &[T], keep: impl Fn(&T) -> bool) {
        for version in &mut self.versions {
            if let Some((dso, _)) = version
                && !keep(&dsos[dso.index()])
            {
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
        aliases.filter_providers(dsos, |library| !(library.indirect || library.copied_dependency));
    }
    // Found once and in parallel, since each one is a cold probe of a table.
    let symbols = Symbols {
        lld: inputs.lld,
        dsos,
        resolution,
        effective,
        definitions: inputs.definitions,
        nodes: inputs.export_node,
    };
    let provided = symbols.versions(par, inputs.dynsyms);
    // Verdef and verneed share one index space. Named definitions occupy the
    // first indices after the base version, whose record is the first.
    let named = inputs.verdefs.len().saturating_sub(1);
    let (mut symbols, needed) = needs::assign(
        dynstr,
        dsos,
        inputs.needed_names,
        named as u16,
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
    let mut undeclared: Vec<(GlobalId, &[u8])> = Vec::new();
    for (&global, (version, _)) in explicit_versions {
        if !version.is_empty() && !own.is_defined(version.as_slice()) {
            undeclared.push((global, version.as_slice()));
        }
    }
    if undeclared.is_empty() {
        return Ok(());
    }
    undeclared.sort_unstable_by_key(|&(global, _)| global);
    if own.records.is_empty() {
        own.define_file(dynstr, base_name.as_bytes())?;
    }
    define_missing(dynstr, undeclared, own)
}

fn define_missing<'a>(
    dynstr: &mut Vec<u8>,
    versions: Vec<(GlobalId, &'a [u8])>,
    own: &mut Own<&'a [u8]>,
) -> Result<()> {
    for (_, version) in versions {
        if !own.is_defined(version) {
            own.define(dynstr, version)?;
        }
    }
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
            aliases.filter_providers(&[DsoId::from_u32(0), DsoId::from_u32(1)], |&id| !omit_second || id != second);
            assert_eq!(storage.1, aliases.versions.as_ptr());
            let mut symbols = vec![bald_elf_types::VER_NDX_LOCAL];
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
        assert_eq!(needs::validate_version_count(n).is_ok(), n <= 32768);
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
