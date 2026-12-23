#![no_std]
#![forbid(unsafe_code)]

pub mod field;
pub mod patch;
pub mod toc_switch;

use bald_binary_read::endian::{ByteOrder, Endian};

/// Decode a thunk's aligned address and shape. The low two bits encode
/// TOC (0), PC-relative (1 or forced 3), and r2-saving (forced 2) thunks.
/// Keeping tags below the address preserves high-half kernel targets.
/// A call that switches TOCs ([`toc_switch::TocSwitch`]) has a shape of its
/// own.
pub const fn thunk_parts(key: u64) -> (u64, u64) {
    if let Some(call) = toc_switch::TocSwitch::of(key) {
        return (call.address, THUNK_SWITCHES_TOC);
    }
    (key & !3, if key & 1 != 0 { 1 } else { key & 2 })
}

/// [`thunk_parts`]'s shape for a thunk that saves r2 and moves it.
pub const THUNK_SWITCHES_TOC: u64 = 4;

/// One ppc64 ABI and byte order. Writers are generic over both, so the
/// common little-endian ELFv2 path needs no byte-order branches.
pub trait Abi: ByteOrder {
    /// ELFv1: functions are called through descriptors, and the TOC save
    /// slot is `40(r1)`.
    const V1: bool;
    /// The instruction a caller's `nop` becomes to reload r2 after a call
    /// that left this module.
    const RESTORE_R2: u32 = if Self::V1 { LD_R2_40_R1 } else { LD_R2_24_R1 };
}

/// Little-endian ELFv2.
#[derive(Clone, Copy)]
pub struct V2;
/// Big-endian ELFv1.
#[derive(Clone, Copy)]
pub struct V1;
/// Big-endian ELFv2: ELFv2 call rules with big-endian fields.
#[derive(Clone, Copy)]
pub struct V2Be;

impl ByteOrder for V2 {
    const ENDIAN: Endian = Endian::Little;
}
impl Abi for V2 {
    const V1: bool = false;
}
impl ByteOrder for V1 {
    const ENDIAN: Endian = Endian::Big;
}
impl Abi for V1 {
    const V1: bool = true;
}
impl ByteOrder for V2Be {
    const ENDIAN: Endian = Endian::Big;
}
impl Abi for V2Be {
    const V1: bool = false;
}

/// st_other bits 5-7: where a function's local entry point sits relative to
/// its global one. 0 means the two coincide and r2 is preserved; 1 means
/// they coincide but the function does not preserve r2 (Power10 code that
/// uses it as a scratch register); 2-6 give an offset of `1 << value` bytes,
/// the size of the global entry's TOC-pointer setup; 7 is reserved.
const STO_PPC64_LOCAL_SHIFT: u8 = 5;
pub const STO_PPC64_LOCAL_MASK: u8 = 0xe0;

/// Where the loader finds the lazy-binding stubs: 32 bytes before the first
/// one. glibc points `.plt` slot `i` at `DT_PPC64_GLINK + 32 + 4 * i`.
pub const DT_PPC64_GLINK: i64 = 0x7000_0000;
/// The optimizations the object's PLT stubs make that the loader must allow
/// for (`__tls_get_addr_opt`, local-entry calls). bald makes none, and says
/// so with a zero, as GNU ld and lld do for such a link.
pub const DT_PPC64_OPT: i64 = 0x7000_0003;
/// `DT_PPC64_OPT` bit: calls may arrive with another TOC pointer in r2 (or,
/// from Power10 code, none), so glibc binds no PLT call to a local entry.
pub const PPC64_OPT_MULTI_TOC: u64 = 2;

bald_indexed_names::define_relocations! {
    pub R_PPC64_NONE = 0,
    pub R_PPC64_ADDR32 = 1,
    pub R_PPC64_ADDR24 = 2,
    pub R_PPC64_ADDR16 = 3,
    pub R_PPC64_ADDR16_LO = 4,
    pub R_PPC64_ADDR16_HI = 5,
    pub R_PPC64_ADDR16_HA = 6,
    pub R_PPC64_ADDR14 = 7,
    pub R_PPC64_ADDR14_BRTAKEN = 8,
    pub R_PPC64_ADDR14_BRNTAKEN = 9,
    pub R_PPC64_REL24 = 10,
    pub R_PPC64_REL14 = 11,
    pub R_PPC64_REL14_BRTAKEN = 12,
    pub R_PPC64_REL14_BRNTAKEN = 13,
    pub R_PPC64_GOT16 = 14,
    pub R_PPC64_GOT16_LO = 15,
    pub R_PPC64_GOT16_HI = 16,
    pub R_PPC64_GOT16_HA = 17,
    pub R_PPC64_COPY = 19,
    pub R_PPC64_GLOB_DAT = 20,
    pub R_PPC64_JMP_SLOT = 21,
    pub R_PPC64_RELATIVE = 22,
    pub R_PPC64_REL32 = 26,
    pub R_PPC64_PLT16_LO = 29,
    pub R_PPC64_PLT16_HI = 30,
    pub R_PPC64_PLT16_HA = 31,
    R_PPC64_ADDR64 = bald_elf_ppc64_abi::R_PPC64_ADDR64,
    pub R_PPC64_ADDR16_HIGHER = 39,
    pub R_PPC64_ADDR16_HIGHERA = 40,
    pub R_PPC64_ADDR16_HIGHEST = 41,
    pub R_PPC64_ADDR16_HIGHESTA = 42,
    pub R_PPC64_REL64 = 44,
    pub R_PPC64_TOC16 = 47,
    pub R_PPC64_TOC16_LO = 48,
    pub R_PPC64_TOC16_HI = 49,
    pub R_PPC64_TOC16_HA = 50,
    R_PPC64_TOC = bald_elf_ppc64_abi::R_PPC64_TOC,
    pub R_PPC64_ADDR16_DS = 56,
    pub R_PPC64_ADDR16_LO_DS = 57,
    pub R_PPC64_GOT16_DS = 58,
    pub R_PPC64_GOT16_LO_DS = 59,
    pub R_PPC64_PLT16_LO_DS = 60,
    pub R_PPC64_TOC16_DS = 63,
    pub R_PPC64_TOC16_LO_DS = 64,
    pub R_PPC64_TLS = 67,
    pub R_PPC64_DTPMOD64 = 68,
    pub R_PPC64_TPREL16 = 69,
    pub R_PPC64_TPREL16_LO = 70,
    pub R_PPC64_TPREL16_HI = 71,
    pub R_PPC64_TPREL16_HA = 72,
    pub R_PPC64_TPREL64 = 73,
    pub R_PPC64_DTPREL16 = 74,
    pub R_PPC64_DTPREL16_LO = 75,
    pub R_PPC64_DTPREL16_HI = 76,
    pub R_PPC64_DTPREL16_HA = 77,
    pub R_PPC64_DTPREL64 = 78,
    pub R_PPC64_GOT_TLSGD16 = 79,
    pub R_PPC64_GOT_TLSGD16_LO = 80,
    pub R_PPC64_GOT_TLSGD16_HI = 81,
    pub R_PPC64_GOT_TLSGD16_HA = 82,
    pub R_PPC64_GOT_TLSLD16 = 83,
    pub R_PPC64_GOT_TLSLD16_LO = 84,
    pub R_PPC64_GOT_TLSLD16_HI = 85,
    pub R_PPC64_GOT_TLSLD16_HA = 86,
    pub R_PPC64_GOT_TPREL16_DS = 87,
    pub R_PPC64_GOT_TPREL16_LO_DS = 88,
    pub R_PPC64_GOT_TPREL16_HI = 89,
    pub R_PPC64_GOT_TPREL16_HA = 90,
    pub R_PPC64_GOT_DTPREL16_DS = 91,
    pub R_PPC64_GOT_DTPREL16_LO_DS = 92,
    pub R_PPC64_GOT_DTPREL16_HI = 93,
    pub R_PPC64_GOT_DTPREL16_HA = 94,
    pub R_PPC64_TPREL16_DS = 95,
    pub R_PPC64_TPREL16_LO_DS = 96,
    pub R_PPC64_TPREL16_HIGHER = 97,
    pub R_PPC64_TPREL16_HIGHERA = 98,
    pub R_PPC64_TPREL16_HIGHEST = 99,
    pub R_PPC64_TPREL16_HIGHESTA = 100,
    pub R_PPC64_DTPREL16_DS = 101,
    pub R_PPC64_DTPREL16_LO_DS = 102,
    pub R_PPC64_DTPREL16_HIGHER = 103,
    pub R_PPC64_DTPREL16_HIGHERA = 104,
    pub R_PPC64_DTPREL16_HIGHEST = 105,
    pub R_PPC64_DTPREL16_HIGHESTA = 106,
    pub R_PPC64_TLSGD = 107,
    pub R_PPC64_TLSLD = 108,
    pub R_PPC64_ADDR16_HIGH = 110,
    pub R_PPC64_ADDR16_HIGHA = 111,
    pub R_PPC64_TPREL16_HIGH = 112,
    pub R_PPC64_TPREL16_HIGHA = 113,
    pub R_PPC64_DTPREL16_HIGH = 114,
    pub R_PPC64_DTPREL16_HIGHA = 115,
    pub R_PPC64_REL24_NOTOC = 116,
    pub R_PPC64_ENTRY = 118,
    pub R_PPC64_PLTSEQ = 119,
    pub R_PPC64_PLTCALL = 120,
    pub R_PPC64_PLTSEQ_NOTOC = 121,
    pub R_PPC64_PLTCALL_NOTOC = 122,
    pub R_PPC64_PCREL_OPT = 123,
    pub R_PPC64_PCREL34 = 132,
    pub R_PPC64_GOT_PCREL34 = 133,
    pub R_PPC64_PLT_PCREL34 = 134,
    pub R_PPC64_PLT_PCREL34_NOTOC = 135,
    pub R_PPC64_TPREL34 = 146,
    pub R_PPC64_DTPREL34 = 147,
    pub R_PPC64_GOT_TLSGD_PCREL34 = 148,
    pub R_PPC64_GOT_TLSLD_PCREL34 = 149,
    pub R_PPC64_GOT_TPREL_PCREL34 = 150,
    /// ELFv1's IFUNC relocation for a descriptor slot: the loader calls the
    /// resolver and copies the descriptor it returns.
    pub R_PPC64_JMP_IREL = 247,
    pub R_PPC64_IRELATIVE = 248,
    pub R_PPC64_REL16 = 249,
    pub R_PPC64_REL16_LO = 250,
    pub R_PPC64_REL16_HI = 251,
    pub R_PPC64_REL16_HA = 252,
    /// Power9-compatible TOC-less call, emitted by GNU as for `bl symbol@notoc`.
    pub R_PPC64_REL24_P9NOTOC = 124,
    pub R_PPC64_D34 = 128,
    pub R_PPC64_D34_LO = 129,
    pub R_PPC64_D34_HI30 = 130,
    pub R_PPC64_D34_HA30 = 131,
    pub R_PPC64_ADDR16_HIGHER34 = 136,
    pub R_PPC64_ADDR16_HIGHERA34 = 137,
    pub R_PPC64_ADDR16_HIGHEST34 = 138,
    pub R_PPC64_ADDR16_HIGHESTA34 = 139,
    pub R_PPC64_REL16DX_HA = 246,
}

pub const NOP: u32 = 0x6000_0000;
/// `cror 15, 15, 15` and `cror 31, 31, 31`, which GCC once emitted in place
/// of a call's `nop`.
pub const CROR_15: u32 = 0x4def_7b82;
pub const CROR_31: u32 = 0x4fff_fb82;
/// `std r2, 24(r1)`: a call stub parks the caller's TOC pointer in the
/// ELFv2 TOC save slot of the caller's frame.
pub const STD_R2_24_R1: u32 = 0xf841_0018;
/// `ld r2, 24(r1)`: what the `nop` after a call through a stub becomes, so
/// the caller gets its own TOC pointer back.
const LD_R2_24_R1: u32 = 0xe841_0018;
/// ELFv1's TOC save slot is `40(r1)`.
pub const STD_R2_40_R1: u32 = 0xf841_0028;
const LD_R2_40_R1: u32 = 0xe841_0028;
pub const MTCTR_R12: u32 = 0x7d89_03a6;
pub const BCTR: u32 = 0x4e80_0420;
/// `add r3, r3, r13`: a general-dynamic call relaxed to initial-exec.
pub const ADD_R3_R3_R13: u32 = 0x7c63_6a14;
pub const ADDIS_R3_R13: u32 = 0x3c6d_0000;
pub const ADDI_R3_R3: u32 = 0x3863_0000;
/// `ld r3, 0(rA)`; rA comes from the instruction it replaces.
pub const LD_R3: u32 = 0xe860_0000;
/// `paddi r3, r13, 0, 0` and `pld r3, 0(0), 1`, prefix word first.
pub const PADDI_R3_R13: (u32, u32) = (0x0600_0000, 0x386d_0000);
pub const PLD_R3_PCREL: (u32, u32) = (0x0410_0000, 0xe460_0000);

/// Whether the short r2-saving thunk at `at`, `std r2, 24(r1); b x`,
/// reaches `target` with its `b`. The long form, which reaches through r2
/// as a TOC caller's long branch does, takes two thunk slots (as mold's
/// 24-byte thunks do).
#[inline]
pub fn save_r2_branch_reaches(at: u64, target: u64) -> bool {
    let v = target.wrapping_sub(at + 4) as i64;
    (-(1 << 25)..(1 << 25)).contains(&v)
}

/// Inputs shared by exact thunk sizing and instruction emission.
#[derive(Clone, Copy)]
pub struct ThunkPolicy {
    pub save_restore: Option<u64>,
    pub toc: u64,
    pub power10: bool,
}

/// Conservative distance threshold; the actual TOC displacement is checked too.
pub const FAR_THUNK: u64 = 1 << 30;

#[inline]
pub fn thunk_is_far(at: u64, target: u64) -> bool {
    at.abs_diff(target) >= FAR_THUNK
}

/// `r12 = r2 + v` for any 64-bit `v`: `lis r12, v@highest; ori r12, r12,
/// v@higher; sldi r12, r12, 32; oris r12, r12, v@h; ori r12, r12, v@l;
/// add r12, r12, r2`.
pub const fn r12_from_toc64(v: u64) -> [u32; 6] {
    [
        0x3d80_0000 | highest(v) as u32,
        0x618c_0000 | higher(v) as u32,
        0x798c_07c6,
        0x658c_0000 | hi(v) as u32,
        0x618c_0000 | lo(v) as u32,
        0x7d8c_1214,
    ]
}

/// Does an `@ha`/`@l` pair reach `v`?
#[inline]
pub const fn fits_ha(v: i64) -> bool {
    let v = v.wrapping_add(0x8000);
    v >= i32::MIN as i64 && v <= i32::MAX as i64
}

/// The TP bias of variant-1 TLS on PowerPC: r13 points 0x7000 past the start
/// of the thread's first TLS block, so a signed 16-bit offset reaches 4 KiB of
/// the runtime's data before it and 60 KiB of the block.
pub const TP_OFFSET: u64 = 0x7000;
/// The DTP bias: `__tls_get_addr` returns 0x8000 past the block's start for
/// an in-module offset of zero.
pub const DTP_OFFSET: u64 = 0x8000;
/// Absolute fields narrower than a pointer, including address-building halves.
#[inline]
pub fn absolute_field(kind: u32) -> bool {
    absolute34(kind)
        || matches!(kind, R_PPC64_ADDR32 | R_PPC64_ADDR16..=R_PPC64_ADDR16_HA
        | R_PPC64_ADDR16_HIGHER..=R_PPC64_ADDR16_HIGHESTA
        | R_PPC64_ADDR16_HIGH | R_PPC64_ADDR16_HIGHA | R_PPC64_ADDR16_DS | R_PPC64_ADDR16_LO_DS)
}
/// Absolute address fields introduced with prefixed 34-bit immediates.
#[inline]
pub fn absolute34(kind: u32) -> bool {
    matches!(kind, R_PPC64_D34..=R_PPC64_D34_HA30 | R_PPC64_ADDR16_HIGHER34..=R_PPC64_ADDR16_HIGHESTA34)
}
/// A slice above the low 34 bits, with carry from the signed low part.
#[inline]
pub fn field34(kind: u32, value: u64) -> u64 {
    let value = if matches!(kind, R_PPC64_D34_HA30 | R_PPC64_ADDR16_HIGHERA34 | R_PPC64_ADDR16_HIGHESTA34) {
        value.wrapping_add(1 << 33)
    } else {
        value
    };
    value
        >> match kind {
            R_PPC64_D34_HI30 | R_PPC64_D34_HA30 | R_PPC64_ADDR16_HIGHER34 | R_PPC64_ADDR16_HIGHERA34 => 34,
            R_PPC64_ADDR16_HIGHEST34 | R_PPC64_ADDR16_HIGHESTA34 => 50,
            _ => 0,
        }
}
/// The TOC pointer (`.TOC.`, what r2 holds) is `.got` + 0x8000, so a 16-bit
/// signed displacement from r2 reaches the first 64 KiB of the TOC.
pub const TOC_BIAS: u64 = 0x8000;

#[inline(always)]
pub const fn lo(v: u64) -> u16 {
    v as u16
}
#[inline(always)]
pub const fn hi(v: u64) -> u16 {
    (v >> 16) as u16
}
#[inline(always)]
pub const fn ha(v: u64) -> u16 {
    (v.wrapping_add(0x8000) >> 16) as u16
}
#[inline(always)]
pub const fn higher(v: u64) -> u16 {
    (v >> 32) as u16
}
#[inline(always)]
pub const fn highera(v: u64) -> u16 {
    (v.wrapping_add(0x8000) >> 32) as u16
}
#[inline(always)]
pub const fn highest(v: u64) -> u16 {
    (v >> 48) as u16
}
#[inline(always)]
pub const fn highesta(v: u64) -> u16 {
    (v.wrapping_add(0x8000) >> 48) as u16
}

/// Bytes from a function's global entry point to its local one, from its
/// st_other; `None` for the reserved encoding 7.
#[inline]
pub const fn local_entry_offset(st_other: u8) -> Option<u64> {
    match (st_other & STO_PPC64_LOCAL_MASK) >> STO_PPC64_LOCAL_SHIFT {
        0 | 1 => Some(0),
        7 => None,
        n => Some(1 << n),
    }
}

/// Does a function with this st_other expect r2 to hold its TOC pointer on
/// entry through its local entry point? Power10 code (encodings 0 and 1)
/// addresses data PC-relatively and does not.
#[inline]
pub const fn uses_toc(st_other: u8) -> bool {
    (st_other & STO_PPC64_LOCAL_MASK) >> STO_PPC64_LOCAL_SHIFT > 1
}

/// Does a function with this st_other return with the caller's r2 intact?
/// Only encoding 1 says it may not.
#[inline]
pub const fn preserves_r2(st_other: u8) -> bool {
    (st_other & STO_PPC64_LOCAL_MASK) >> STO_PPC64_LOCAL_SHIFT != 1
}

/// Store a 34-bit displacement into a Power10 prefixed instruction: the high
/// 18 bits in the prefix word, the low 16 in the suffix. Both words are in
/// the ABI's byte order in `pair`, prefix first.
#[inline]
pub fn patch34<A: Abi>(pair: &mut [u8], v: u64) {
    let prefix = A::get32(&pair[..4]);
    let suffix = A::get32(&pair[4..8]);
    A::put32(&mut pair[..4], (prefix & 0xfffc_0000) | ((v >> 16) as u32 & 0x3_ffff));
    A::put32(&mut pair[4..8], (suffix & 0xffff_0000) | (v as u32 & 0xffff));
}

/// Rewrite a PC-relative `pld rt, sym@got@pcrel` into `paddi rt, sym@pcrel`,
/// keeping its registers and displacement: lld's GOT relaxation. Any other
/// instruction is left as it is and gives `false`.
pub fn pld_to_paddi<A: Abi>(pair: &mut [u8]) -> bool {
    let prefix = A::get32(&pair[..4]);
    let suffix = A::get32(&pair[4..8]);
    if prefix & 0xff10_0000 != 0x0410_0000 || suffix & 0xfc00_0000 != 0xe400_0000 {
        return false;
    }
    A::put32(&mut pair[..4], (prefix & 0x00ff_ffff) | 0x0600_0000);
    A::put32(&mut pair[4..8], (suffix & 0x03ff_ffff) | 0x3800_0000);
    true
}

/// Does a 34-bit signed displacement hold `v`?
#[inline]
pub const fn fits34(v: i64) -> bool {
    v >= -(1 << 33) && v < (1 << 33)
}

/// The D-form (or DS-form, with its low bits) twin of an X-form
/// load/store/add, for initial-exec → local-exec: `lwzx rt, ra, r13` names
/// its thread-local through the `R_PPC64_TLS` marker, and becomes
/// `lwz rt, x@tprel@l(ra)` once the offset is a link-time constant. Returns
/// the new primary opcode bits and whether the displacement is DS-scaled.
pub const fn tls_d_form(insn: u32) -> Option<(u32, bool)> {
    if insn >> 26 != 31 {
        return None;
    }
    let (op, ds) = match (insn >> 1) & 0x3ff {
        87 => (34, false),  // lbzx -> lbz
        279 => (40, false), // lhzx -> lhz
        343 => (42, false), // lhax -> lha
        23 => (32, false),  // lwzx -> lwz
        535 => (48, false), // lfsx -> lfs
        599 => (50, false), // lfdx -> lfd
        215 => (38, false), // stbx -> stb
        407 => (44, false), // sthx -> sth
        151 => (36, false), // stwx -> stw
        663 => (52, false), // stfsx -> stfs
        727 => (54, false), // stfdx -> stfd
        266 => (14, false), // add -> addi
        21 => (58, true),   // ldx -> ld
        149 => (62, true),  // stdx -> std
        // lwax -> lwa: DS-form 58 with the low bits selecting lwa.
        341 => return Some(((58 << 26) | 2, true)),
        _ => return None,
    };
    Some((op << 26, ds))
}

/// `.plt` layout. The section starts with the eight-byte tail every call
/// stub branches to (`mtctr r12; bctr`), then the 52-byte lazy-binding
/// resolver, then one `b resolver` per entry — the glink stubs the loader
/// points each `.plt` slot at until it binds it, found through
/// `DT_PPC64_GLINK` — and after that, 16-byte aligned, the call stubs:
/// `std r2, 24(r1); addis r12, r2, slot@toc@ha; ld r12, slot@toc@l(r12);
/// b tail`, whose `bl` callers reload r2 from the frame afterwards.
pub const PLT_TAIL: u64 = 0;
pub const PLT_RESOLVER: u64 = 8;
const PLT_RESOLVER_SIZE: u64 = 52;
pub const PLT_GLINK: u64 = PLT_RESOLVER + PLT_RESOLVER_SIZE;

/// Bytes ahead of the first call stub in a PLT of `count` entries.
pub const fn plt_header_size(count: u64) -> u64 {
    (PLT_GLINK + 4 * count).next_multiple_of(16)
}

/// After the call stubs, `.plt` repeats them for Power10 callers
/// (`R_PPC64_REL24_NOTOC`), which keep no TOC pointer in r2: each loads its
/// slot PC-relatively (`pld r12, slot@pcrel; mtctr r12; bctr`) and saves
/// nothing. A caller that never uses one leaves it unexecuted, so it needs
/// no Power10 processor. The offset from a call stub to its twin, in a PLT of
/// `count` entries:
pub const fn plt_notoc_shift(count: u64) -> u64 {
    16 * count
}

/// `.iplt` holds three stubs per IFUNC. First the one that is the IFUNC's
/// address, which any caller may reach through a pointer — from any module,
/// with any r2 — so it finds its slot without r2 or Power10 instructions:
/// `mflr r0; bl tail; .quad slot - here`, the shared tail reading the
/// displacement through the link register. Then the call stubs of a TOC
/// caller and their shared tail, the PLT stubs' shape; then the Power10
/// twins. The offsets from the first to the other two, for `count` IFUNCs:
pub const fn iplt_toc_shift(count: u64) -> u64 {
    16 * count + 32
}
pub const fn iplt_notoc_shift(count: u64) -> u64 {
    32 * count + 48
}
pub const fn iplt_size(count: u64) -> u64 {
    48 * count + 48
}

/// ELFv1's `.plt` has the same landmarks at other sizes: a 16-byte tail
/// (`ld r12, 0(r11); ld r2, 8(r11); mtctr r12; bctr`, r11 pointing at the
/// callee's descriptor), mold's 44-byte resolver, then the glink stubs
/// (`li r0, i; b resolver`, or `lis; ori; b` from index 0x8000 on, the
/// strides glibc steps through), and 16-byte aligned, the call stubs
/// `std r2, 40(r1); addis r11, r2, slot@toc@ha; addi r11, r11, slot@toc@l;
/// b tail`. The first glink stub is at `PLT_GLINK` in both ABIs.
pub const V1_PLT_RESOLVER: u64 = 16;
const V1_PLT_RESOLVER_SIZE: u64 = 44;
const _: () = core::assert!(V1_PLT_RESOLVER + V1_PLT_RESOLVER_SIZE == PLT_GLINK);

/// Offset of glink stub `i` from the first.
pub const fn v1_glink_offset(i: u64) -> u64 {
    if i < 0x8000 { 8 * i } else { 8 * 0x8000 + 12 * (i - 0x8000) }
}

/// Bytes ahead of the first call stub in an ELFv1 PLT of `count` entries.
pub const fn v1_plt_header_size(count: u64) -> u64 {
    (PLT_GLINK + v1_glink_offset(count)).next_multiple_of(16)
}

/// ELFv1 `.got.plt` (the psABI's `.plt`): descriptor slots the loader fills,
/// the first reserved for its resolver and link map.
pub const V1_DESCRIPTOR: u64 = 24;
pub const fn v1_got_plt_size(count: u64) -> u64 {
    V1_DESCRIPTOR * (count + 1)
}

/// ELFv1 `.iplt`: one call stub per IFUNC, of the PLT stubs' shape, then
/// their shared tail. The IFUNC's address is its `.igot` descriptor slot
/// (`R_PPC64_JMP_IREL`), which a pointer can be called through from any
/// module, so no address stub is needed.
pub const fn v1_iplt_size(count: u64) -> u64 {
    16 * count + 16
}

/// `DT_PPC64_GLINK`: glibc reads its lazy stubs from 32 bytes past it.
pub const fn dt_glink(plt_addr: u64) -> u64 {
    plt_addr + PLT_GLINK - 32
}

/// How many bytes from its instruction a relocation may touch, for the
/// bounds check ahead of it. The TLS markers rewrite the call and the `nop`
/// after it. A plain 16-bit field (`halfword_field`) touches its halfword
/// alone, which may be data at the end of a section rather than half an
/// instruction, so a field that fails this check may still be in bounds.
#[inline]
pub fn reloc_width(rtype: u32) -> usize {
    match rtype {
        // `R_PPC64_TOC` is a descriptor's doubleword, written as ADDR64 is.
        R_PPC64_ADDR64 | R_PPC64_TOC | R_PPC64_REL64 | R_PPC64_DTPREL64 | R_PPC64_TPREL64 => 8,
        R_PPC64_D34..=R_PPC64_D34_HA30
        | R_PPC64_PCREL34
        | R_PPC64_GOT_PCREL34
        | R_PPC64_PLT_PCREL34
        | R_PPC64_PLT_PCREL34_NOTOC
        | R_PPC64_TPREL34
        | R_PPC64_DTPREL34
        | R_PPC64_GOT_TLSGD_PCREL34
        | R_PPC64_GOT_TLSLD_PCREL34
        | R_PPC64_GOT_TPREL_PCREL34 => 8,
        // The call and the `nop` after it.
        R_PPC64_TLSGD | R_PPC64_TLSLD => 8,
        _ => 4,
    }
}

/// Bounds begin at the field for plain integers (which may be unaligned),
/// and at the enclosing instruction for its halfwords and TLS markers.
fn relocation_start(rtype: u32, offset: usize) -> usize {
    if matches!(
        rtype,
        R_PPC64_ADDR64
            | R_PPC64_TOC
            | R_PPC64_REL64
            | R_PPC64_DTPREL64
            | R_PPC64_TPREL64
            | R_PPC64_ADDR32
            | R_PPC64_REL32
    ) {
        offset
    } else {
        field::insn(offset)
    }
}

/// Where a relocation's bytes end: past its instruction window, and past
/// the field it names at its own offset, which `.reloc x+7, ...` can put
/// anywhere. TLS markers name the instruction they sit in.
pub fn relocation_end(rtype: u32, offset: usize) -> Option<usize> {
    let window = relocation_start(rtype, offset).checked_add(reloc_width(rtype))?;
    let field = match rtype {
        R_PPC64_TLS | R_PPC64_TLSGD | R_PPC64_TLSLD => 0,
        _ if sixteen_bit_field(rtype) => 2,
        _ => reloc_width(rtype),
    };
    Some(window.max(offset.checked_add(field)?))
}

/// The relocations, other than `R_PPC64_REL16DX_HA`, that write a 16-bit
/// field at their offset (as opposed to [`halfword_field`], those that
/// write nothing else).
pub fn sixteen_bit_field(rtype: u32) -> bool {
    const SET: [u64; 4] = {
        #[rustfmt::skip]
        let rtypes = [
            R_PPC64_ADDR16, R_PPC64_ADDR16_LO, R_PPC64_ADDR16_HI, R_PPC64_ADDR16_HA, R_PPC64_GOT16, R_PPC64_GOT16_LO,
            R_PPC64_GOT16_HI, R_PPC64_GOT16_HA, R_PPC64_PLT16_LO, R_PPC64_PLT16_HI, R_PPC64_PLT16_HA,
            R_PPC64_ADDR16_HIGHER, R_PPC64_ADDR16_HIGHERA, R_PPC64_ADDR16_HIGHEST, R_PPC64_ADDR16_HIGHESTA,
            R_PPC64_TOC16, R_PPC64_TOC16_LO, R_PPC64_TOC16_HI, R_PPC64_TOC16_HA, R_PPC64_ADDR16_DS,
            R_PPC64_ADDR16_LO_DS, R_PPC64_GOT16_DS, R_PPC64_GOT16_LO_DS, R_PPC64_PLT16_LO_DS, R_PPC64_TOC16_DS,
            R_PPC64_TOC16_LO_DS, R_PPC64_TPREL16, R_PPC64_TPREL16_LO, R_PPC64_TPREL16_HI, R_PPC64_TPREL16_HA,
            R_PPC64_DTPREL16, R_PPC64_DTPREL16_LO, R_PPC64_DTPREL16_HI, R_PPC64_DTPREL16_HA, R_PPC64_GOT_TLSGD16,
            R_PPC64_GOT_TLSGD16_LO, R_PPC64_GOT_TLSGD16_HI, R_PPC64_GOT_TLSGD16_HA, R_PPC64_GOT_TLSLD16,
            R_PPC64_GOT_TLSLD16_LO, R_PPC64_GOT_TLSLD16_HI, R_PPC64_GOT_TLSLD16_HA, R_PPC64_GOT_TPREL16_DS,
            R_PPC64_GOT_TPREL16_LO_DS, R_PPC64_GOT_TPREL16_HI, R_PPC64_GOT_TPREL16_HA, R_PPC64_GOT_DTPREL16_DS,
            R_PPC64_GOT_DTPREL16_LO_DS, R_PPC64_GOT_DTPREL16_HI, R_PPC64_GOT_DTPREL16_HA, R_PPC64_TPREL16_DS,
            R_PPC64_TPREL16_LO_DS, R_PPC64_TPREL16_HIGHER, R_PPC64_TPREL16_HIGHERA, R_PPC64_TPREL16_HIGHEST,
            R_PPC64_TPREL16_HIGHESTA, R_PPC64_DTPREL16_DS, R_PPC64_DTPREL16_LO_DS, R_PPC64_DTPREL16_HIGHER,
            R_PPC64_DTPREL16_HIGHERA, R_PPC64_DTPREL16_HIGHEST, R_PPC64_DTPREL16_HIGHESTA, R_PPC64_ADDR16_HIGH,
            R_PPC64_ADDR16_HIGHA, R_PPC64_TPREL16_HIGH, R_PPC64_TPREL16_HIGHA, R_PPC64_DTPREL16_HIGH,
            R_PPC64_DTPREL16_HIGHA, R_PPC64_REL16, R_PPC64_REL16_LO, R_PPC64_REL16_HI, R_PPC64_REL16_HA,
            R_PPC64_ADDR16_HIGHER34, R_PPC64_ADDR16_HIGHERA34, R_PPC64_ADDR16_HIGHEST34, R_PPC64_ADDR16_HIGHESTA34,
        ];
        let mut set = [0; 4];
        let mut i = 0;
        while i < rtypes.len() {
            set[rtypes[i] as usize / 64] |= 1 << (rtypes[i] % 64);
            i += 1;
        }
        set
    };
    rtype < 256 && SET[rtype as usize / 64] & 1 << (rtype % 64) != 0
}

/// The relocations that only rewrite the 16-bit field at their offset.
pub fn halfword_field(rtype: u32) -> bool {
    matches!(
        rtype,
        R_PPC64_ADDR16
            | R_PPC64_ADDR16_LO
            | R_PPC64_ADDR16_HI
            | R_PPC64_ADDR16_HA
            | R_PPC64_ADDR16_HIGH
            | R_PPC64_ADDR16_HIGHA
            | R_PPC64_ADDR16_HIGHER
            | R_PPC64_ADDR16_HIGHERA
            | R_PPC64_ADDR16_HIGHEST
            | R_PPC64_ADDR16_HIGHESTA
            | R_PPC64_ADDR16_HIGHER34
            | R_PPC64_ADDR16_HIGHERA34
            | R_PPC64_ADDR16_HIGHEST34
            | R_PPC64_ADDR16_HIGHESTA34
            | R_PPC64_ADDR16_DS
            | R_PPC64_ADDR16_LO_DS
            | R_PPC64_TOC16
            | R_PPC64_REL16
            | R_PPC64_REL16_LO
            | R_PPC64_REL16_HI
            | R_PPC64_REL16_HA
    )
}

/// BFD rounds the earliest TOC table down to 256 bytes; LLD uses the GOT.
pub fn toc_pointer(got: u64, toc: Option<u64>, lld: bool) -> u64 {
    let first = if lld { got } else { toc.map_or(got, |toc| toc.min(got)) & !255 };
    first.wrapping_add(0x8000)
}

/// The unsplit 16-bit forms that require the small code model's TOC window.
#[inline]
pub fn toc_relative16(rtype: u32) -> bool {
    matches!(
        rtype,
        R_PPC64_TOC16
            | R_PPC64_TOC16_DS
            | R_PPC64_GOT16
            | R_PPC64_GOT16_DS
            | R_PPC64_GOT_TLSGD16
            | R_PPC64_GOT_TLSLD16
            | R_PPC64_GOT_TPREL16_DS
    )
}

#[test]
fn relocation_names_follow_abi_numbers_across_gaps() {
    assert_eq!(rtype_name(0), Some("R_PPC64_NONE"));
    assert_eq!(rtype_name(18), None);
    assert_eq!(rtype_name(38), Some("R_PPC64_ADDR64"));
    assert_eq!(rtype_name(51), Some("R_PPC64_TOC"));
    assert_eq!(rtype_name(124), Some("R_PPC64_REL24_P9NOTOC"));
    assert_eq!(rtype_name(246), Some("R_PPC64_REL16DX_HA"));
    assert_eq!(rtype_name(u32::MAX), None);
}
