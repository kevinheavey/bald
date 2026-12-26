#![forbid(unsafe_code)]
use bald_coff::CoffObject;
use bald_pe_write_plan::Def;
use bald_pe_write_prepare::Prepared;
use bstr::BString;
use rustc_hash::{FxHashMap, FxHashSet};
pub struct Inputs<'r, 'a> {
    pub options: &'r bald_pe_write_plan::PeOptions,
    pub symtab_policy: &'r [u8],
    pub objects: &'r [CoffObject<'a>],
    pub code: &'r bald_pe_incr_refs::CodeReferences,
    pub guard: Option<bald_pe_incr_synthetic::Guard<'static>>,
    pub guard_pending: &'r [(Vec<u8>, u32)],
    pub tls_alignments: &'r [(u32, u16)],
    pub prepared: &'r Prepared<'a>,
    pub definitions: &'r bald_pe_names::names::NameMap<'a, Def>,
    pub absolutes: &'r FxHashMap<&'a [u8], u64>,
    pub unresolved: &'r FxHashSet<&'a [u8]>,
    pub local_rvas: &'r bald_pe_local_rvas::LocalRvas,
    pub import_slots: &'r FxHashMap<BString, u64>,
    pub import_thunks: &'r FxHashMap<BString, u64>,
    pub hot: &'r FxHashSet<String>,
    pub archives: &'r [(String, [u8; 16])],
    pub indexes: &'r [bald_pe_write_plan::ArchiveIndex],
    pub importable: &'r bald_pe_write_plan::Importable,
    pub offers: &'r bald_pe_archive_offers::Offers,
    pub digests: &'r [[u8; 16]],
    /// Per object, its PDB type-merge state, if recorded.
    pub pdb_states: &'r [Vec<u8>],
    pub image: &'r [u8],
    pub entry: &'r str,
    /// `/IGNORE:4217`: no local import warns.
    pub ignore_local_imports: bool,
    /// The short imports a hashed CodeView GUID mixes, if it is one.
    pub guid_imports: Option<&'r [bald_coff_archive::ShortImport]>,
}

impl Inputs<'_, '_> {
    /// Whether `name`, defined as `def`, is the pointer lld-link mode makes
    /// for an `__imp_X` of the link's own X, and not another definition:
    /// `/ALTERNATENAME:__imp_X=Y` with a COMMON Y has no input symbol either.
    pub fn is_local_import(&self, name: &[u8], def: &Def) -> bool {
        if !name.starts_with(b"__imp_")
            || def.source().is_some()
            || self.import_thunks.get::<[u8]>(name) == Some(&def.rva)
        {
            return false;
        }
        let (weak, alternate) = (&self.prepared.coff_weak_by_source, &self.prepared.alternate_by_source);
        let next = |name: &&[u8]| weak.get(*name).or_else(|| alternate.get(*name)).copied();
        !(std::iter::successors(next(&name), next).take(weak.len() + alternate.len()))
            .any(|target| self.definitions.get(target).is_some_and(|target| target.rva == def.rva))
    }

    /// Unknown GNU partial-link bindings must not masquerade as the valid
    /// absolute u64::MAX in a retained patch. Gone requires fresh resolution.
    pub fn absolute(&self, name: &[u8], value: u64) -> bald_pe_incr_model::Resolved {
        if self.unresolved.contains(name) {
            bald_pe_incr_model::Resolved::Gone
        } else {
            bald_pe_incr_model::Resolved::Absolute(value)
        }
    }
}
