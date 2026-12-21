//! LLD names a shared library's GNU-unique thread-local in its general
//! dynamic module record even where `-Bsymbolic` binds the variable
//! locally. The loader answers from its unique table, so every module that
//! defines a C++ `inline thread_local` shares one instance. Bald writes the
//! whole pair by name instead: LLD keeps a local offset beside that module,
//! which reads another module's block once the table names it. Descriptor
//! and initial-exec slots stay local, as in LLD.
use bald_got_key::{GotEntry, GotTarget};
use bald_input_types::GlobalId;
use bald_reloc_scan::{GF_INTERPOSABLE, ScanResult};
use bald_resolve_types::{Resolution, UniqueState};
use rustc_hash::FxHashSet;

pub(crate) fn bind_by_name(resolution: &Resolution, exports: &[GlobalId], scans: &[ScanResult], flags: &mut [u8]) {
    let candidate = |id: GlobalId| {
        let global = &resolution.globals[id.index()];
        flags[id.index()] & GF_INTERPOSABLE == 0 && global.unique == UniqueState::SELECTED && global.visibility() == 0
    };
    let mut named = FxHashSet::default();
    let mut other = FxHashSet::default();
    for entry in scans.iter().flat_map(|scan| &scan.got) {
        match *entry {
            GotEntry::TlsIndex(GotTarget::Global(id)) if candidate(id) => {
                named.insert(id);
            }
            GotEntry::TlsDesc(GotTarget::Global(id))
            | GotEntry::AuthTlsDesc(GotTarget::Global(id))
            | GotEntry::TpOff(GotTarget::Global(id))
            | GotEntry::NegTpOff(GotTarget::Global(id)) => {
                other.insert(id);
            }
            GotEntry::TlsIndex(_)
            | GotEntry::TlsDesc(_)
            | GotEntry::AuthTlsDesc(_)
            | GotEntry::TpOff(_)
            | GotEntry::NegTpOff(_)
            | GotEntry::TpOffAt(..)
            | GotEntry::TlsLdIndex
            | GotEntry::DtpOff(_)
            | GotEntry::DtpOffAt(..)
            | GotEntry::Addr(_)
            | GotEntry::AddrAt(..)
            | GotEntry::AuthAddr(_) => {}
        }
    }
    named.retain(|id| !other.contains(id));
    if named.is_empty() {
        return;
    }
    for &id in exports.iter().filter(|id| named.contains(id)) {
        flags[id.index()] |= GF_INTERPOSABLE;
    }
}
