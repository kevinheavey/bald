//! GOT keys: what a GOT slot holds for which symbol. Hashing keeps the
//! ordinary global slots to one word.
use bald_input_types::{FileId, GlobalId, SectionRelocationId, SymbolId};
use std::hash::{Hash, Hasher};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum GotTarget {
    Global(GlobalId),
    Local(FileId, SymbolId),
}

impl GotTarget {
    #[inline]
    pub const fn global(index: GlobalId) -> Self {
        Self::Global(index)
    }

    #[inline]
    pub const fn local(file: FileId, symbol: SymbolId) -> Self {
        Self::Local(file, symbol)
    }
}

/// One GOT entry. Address and TP-offset entries occupy one 8-byte slot; the
/// `tls_index` entries that un-relaxed general/local-dynamic TLS sequences
/// point at occupy two (module id + offset within the module's TLS block).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum GotEntry {
    /// The symbol's address (plain GOTPCREL indirection / GLOB_DAT).
    Addr(GotTarget),
    /// A PPC64 GOT16 reference with a nonzero addend. Store its input site,
    /// keeping ordinary GOT keys at 16 bytes on every architecture.
    AddrAt(FileId, SectionRelocationId),
    /// The symbol's TP-relative offset (initial-exec, GOTTPOFF).
    TpOff(GotTarget),
    /// GNU PPC64 initial-exec offset keyed by symbol and addend.
    TpOffAt(FileId, SectionRelocationId),
    /// That offset negated, for i386 code that subtracts it from the
    /// thread pointer (R_386_TLS_IE_32, filled by R_386_TLS_TPOFF32).
    NegTpOff(GotTarget),
    /// tls_index for general-dynamic __tls_get_addr calls (shared libraries).
    TlsIndex(GotTarget),
    /// tls_index for local-dynamic: module id + offset 0 (one per module).
    TlsLdIndex,
    /// TLSDESC descriptor (resolver fn ptr + argument), lazily resolved by
    /// the loader via an R_X86_64_TLSDESC record (shared libraries).
    TlsDesc(GotTarget),
    /// The module-relative TLS offset (PPC64 GOT_DTPREL).
    DtpOff(GotTarget),
    /// The same offset for a GNU PPC64 reference with a nonzero addend.
    DtpOffAt(FileId, SectionRelocationId),
    /// PAuth address slot; never aliases the ordinary address entry.
    AuthAddr(GotTarget),
    /// Descriptor whose resolver is authenticated with its slot address.
    AuthTlsDesc(GotTarget),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum AuthEntry {
    Addr(GotTarget),
    TlsDesc(GotTarget),
}
// Hash ordinary global slots with one word. Derived enum hashing adds a
// discriminant write at every nested enum and grows with rare slot kinds.
impl Hash for GotEntry {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        let (kind, target) = match *self {
            Self::Addr(target) => (0, target),
            Self::TpOff(target) => (2, target),
            Self::NegTpOff(target) => (3, target),
            Self::TlsIndex(target) => (4, target),
            Self::TlsDesc(target) => (6, target),
            Self::DtpOff(target) => (7, target),
            Self::AuthAddr(target) => (10, target),
            Self::AuthTlsDesc(target) => (11, target),
            Self::AddrAt(file, site) | Self::DtpOffAt(file, site) | Self::TpOffAt(file, site) => {
                let kind = if matches!(self, Self::AddrAt(..)) {
                    1u64
                } else if matches!(self, Self::DtpOffAt(..)) {
                    8
                } else {
                    9
                };
                state.write_u64((kind << 32) | u64::from(file.get()));
                state.write_u64((u64::from(site.section().get()) << 32) | u64::from(site.relocation().get()));
                return;
            }
            Self::TlsLdIndex => {
                state.write_u64(5u64 << 32);
                return;
            }
        };
        match target {
            GotTarget::Global(global) => state.write_u64((kind << 32) | u64::from(global.get())),
            GotTarget::Local(file, symbol) => {
                state.write_u64(((kind | 0x80) << 32) | u64::from(file.get()));
                state.write_u32(symbol.get());
            }
        }
    }
}

impl GotEntry {
    /// How many bytes this entry occupies, at the target's word size: one
    /// word for an address or a TP offset, two for the pairs.
    pub fn size(self, word: u64) -> u64 {
        match self {
            GotEntry::Addr(_)
            | GotEntry::AddrAt(..)
            | GotEntry::TpOff(_)
            | GotEntry::TpOffAt(..)
            | GotEntry::NegTpOff(_)
            | GotEntry::DtpOff(_)
            | GotEntry::DtpOffAt(..)
            | GotEntry::AuthAddr(_) => word,
            GotEntry::TlsIndex(_) | GotEntry::TlsLdIndex | GotEntry::TlsDesc(_) | GotEntry::AuthTlsDesc(_) => word * 2,
        }
    }
}
const _: [(); 16] = [(); std::mem::size_of::<GotEntry>()];
