//! The stubs of all IFUNCs that the files of a link use.
use bald_input_types::FileRef;
use bald_iplt_table::IpltTable;
use bald_resolve_types::Resolution;
use rustc_hash::FxHashMap;

/// If a stub is the address of one name of an IFUNC, it is the address of all names that the files use.
pub fn share_marked(
    iplt: &IpltTable,
    per_file: &[bald_reloc_scan::ScanResult],
    canonical: &mut rustc_hash::FxHashSet<bald_got_key::GotTarget>,
) {
    if iplt.slots.len() == iplt.keys.len() {
        return;
    }
    let mut stubs = vec![false; iplt.keys.len()];
    for scan in per_file {
        if let Some(targets) = &scan.canonical_ifuncs {
            crate::mark_stubs(iplt, targets, &mut stubs);
        }
    }
    for scan in per_file {
        crate::share_stubs(iplt, &scan.ifunc_targets, &stubs, canonical);
    }
}

/// Which stubs of IFUNCs are their addresses.
#[derive(Clone, Copy)]
pub struct Uses {
    pub lld: bool,
    pub gnu_canonical: bool,
    pub separate_direct: bool,
    pub descriptor_direct: bool,
}

/// Give each IFUNC that the files use a stub, and note those whose address code computes. `direct`
/// gets the ones for which [`Uses::separate_direct`] asks. Returns the longest list of GOT entries and
/// whether its file defers them, or nothing if there are too many stubs.
#[inline(always)]
pub fn gather<'a>(
    scans: &'a [bald_reloc_scan::ScanResult],
    (files, resolution): (&[FileRef], &Resolution),
    how: Uses,
    global_flags: &mut [u8],
    iplt: &mut IpltTable,
    direct_ifuncs: &mut rustc_hash::FxHashSet<bald_got_key::GotTarget>,
) -> Option<(&'a [bald_got_key::GotEntry], bool)> {
    let mut ifunc_places = FxHashMap::default();
    let mut largest_got: &[bald_got_key::GotEntry] = &[];
    let mut largest_deferred = false;
    for scan in scans {
        if scan.got.len() > largest_got.len() {
            largest_got = &scan.got;
            largest_deferred = scan.deferred_global_addresses;
        }
        if let Some(targets) = &scan.canonical_ifuncs {
            if how.gnu_canonical && iplt.canonical.is_empty() {
                iplt.canonical.reserve(targets.len());
            }
            if how.separate_direct && direct_ifuncs.is_empty() {
                direct_ifuncs.reserve(targets.len());
            }
            for &target in targets.iter() {
                if how.separate_direct {
                    direct_ifuncs.insert(target);
                }
                if how.descriptor_direct {
                    continue;
                }
                if !how.lld {
                    if how.gnu_canonical {
                        iplt.canonical.insert(target);
                    }
                    continue;
                }
                iplt.canonical.insert(target);
                if let bald_got_key::GotTarget::Global(global) = target {
                    global_flags[global.index()] &= !bald_reloc_scan::GF_IFUNC;
                }
            }
        }
        if !scan.ifunc_targets.is_empty()
            && !crate::add_targets(iplt, &mut ifunc_places, (files, resolution), &scan.ifunc_targets, how.lld)
        {
            return None;
        }
    }
    Some((largest_got, largest_deferred))
}
