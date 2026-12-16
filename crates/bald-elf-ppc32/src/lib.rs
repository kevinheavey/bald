//! 32-bit PowerPC (EM_PPC, big-endian, the SysV "secure PLT" ABI):
//! relocation numbers and names, the psABI's constants, and the code bald
//! synthesizes — PLT header and entries, IFUNC stubs and branch thunks —
//! after mold's `arch-ppc32.cc`
//! (<https://github.com/rui314/psabi/blob/main/ppc32.pdf>).
//!
//! The ISA has no PC-relative loads, so every stub finds itself with
//! `bcl 20,31,.+4` and reaches its `.got.plt` slot 16-bit half by half. None
//! relies on r30, the per-object `.got2` pointer `-fPIC` code keeps, which
//! is why one PLT entry serves every caller.
#![no_std]
#![forbid(unsafe_code)]

/// `.got.plt`'s address, where glibc's loader installs its resolver and link
/// map for lazy binding (the secure-PLT ABI's `_GLOBAL_OFFSET_TABLE_`).
pub const DT_PPC_GOT: i64 = 0x7000_0000;
/// Variant-1 TLS with PowerPC's biases: DTP-relative offsets count from
/// 0x8000 past the block's start (the thread pointer, r2, sits at 0x7000; see
/// `bald_elf_ppc64::TP_OFFSET`), so a 16-bit signed displacement reaches more
/// of it.
pub const DTP_OFFSET: u64 = 0x8000;

bald_indexed_names::define_relocations! {
    pub R_PPC_NONE = 0,
    pub R_PPC_ADDR32 = 1,
    pub R_PPC_ADDR24 = 2,
    pub R_PPC_ADDR16 = 3,
    pub R_PPC_ADDR16_LO = 4,
    pub R_PPC_ADDR16_HI = 5,
    pub R_PPC_ADDR16_HA = 6,
    pub R_PPC_ADDR14 = 7,
    pub R_PPC_ADDR14_BRTAKEN = 8,
    pub R_PPC_ADDR14_BRNTAKEN = 9,
    pub R_PPC_REL24 = 10,
    pub R_PPC_REL14 = 11,
    pub R_PPC_REL14_BRTAKEN = 12,
    pub R_PPC_REL14_BRNTAKEN = 13,
    pub R_PPC_GOT16 = 14,
    pub R_PPC_GOT16_LO = 15,
    pub R_PPC_GOT16_HI = 16,
    pub R_PPC_GOT16_HA = 17,
    /// A call through the PLT. Its addend is the offset of r30 from the
    /// caller's `.got2` (0x8000 under `-fPIC`), which only GNU ld's per-object
    /// call stubs use.
    pub R_PPC_PLTREL24 = 18,
    pub R_PPC_COPY = 19,
    pub R_PPC_GLOB_DAT = 20,
    pub R_PPC_JMP_SLOT = 21,
    pub R_PPC_RELATIVE = 22,
    /// A `bl` that must not go through the PLT (`@local`).
    pub R_PPC_LOCAL24PC = 23,
    pub R_PPC_UADDR32 = 24,
    pub R_PPC_UADDR16 = 25,
    pub R_PPC_REL32 = 26,
    pub R_PPC_PLT32 = 27,
    pub R_PPC_PLTREL32 = 28,
    pub R_PPC_PLT16_LO = 29,
    pub R_PPC_PLT16_HI = 30,
    pub R_PPC_PLT16_HA = 31,
    R_PPC_SDAREL16 = 32,
    R_PPC_SECTOFF = 33,
    R_PPC_SECTOFF_LO = 34,
    R_PPC_SECTOFF_HI = 35,
    R_PPC_SECTOFF_HA = 36,
    pub R_PPC_ADDR30 = 37,
    pub R_PPC_TLS = 67,
    pub R_PPC_DTPMOD32 = 68,
    pub R_PPC_TPREL16 = 69,
    pub R_PPC_TPREL16_LO = 70,
    pub R_PPC_TPREL16_HI = 71,
    pub R_PPC_TPREL16_HA = 72,
    pub R_PPC_TPREL32 = 73,
    pub R_PPC_DTPREL16 = 74,
    pub R_PPC_DTPREL16_LO = 75,
    pub R_PPC_DTPREL16_HI = 76,
    pub R_PPC_DTPREL16_HA = 77,
    pub R_PPC_DTPREL32 = 78,
    pub R_PPC_GOT_TLSGD16 = 79,
    pub R_PPC_GOT_TLSGD16_LO = 80,
    pub R_PPC_GOT_TLSGD16_HI = 81,
    pub R_PPC_GOT_TLSGD16_HA = 82,
    pub R_PPC_GOT_TLSLD16 = 83,
    pub R_PPC_GOT_TLSLD16_LO = 84,
    pub R_PPC_GOT_TLSLD16_HI = 85,
    pub R_PPC_GOT_TLSLD16_HA = 86,
    pub R_PPC_GOT_TPREL16 = 87,
    pub R_PPC_GOT_TPREL16_LO = 88,
    pub R_PPC_GOT_TPREL16_HI = 89,
    pub R_PPC_GOT_TPREL16_HA = 90,
    R_PPC_GOT_DTPREL16 = 91,
    R_PPC_GOT_DTPREL16_LO = 92,
    R_PPC_GOT_DTPREL16_HI = 93,
    R_PPC_GOT_DTPREL16_HA = 94,
    pub R_PPC_TLSGD = 95,
    pub R_PPC_TLSLD = 96,
    pub R_PPC_PLTSEQ = 119,
    pub R_PPC_PLTCALL = 120,
    pub R_PPC_IRELATIVE = 248,
    pub R_PPC_REL16 = 249,
    pub R_PPC_REL16_LO = 250,
    pub R_PPC_REL16_HI = 251,
    pub R_PPC_REL16_HA = 252,
    pub R_PPC_REL16DX_HA = 246,
}

/// Bytes of the PLT header (the lazy resolver's entry) and of each PLT
/// entry. An IFUNC stub is an entry's size too.
pub const PLT_HEADER_SIZE: u64 = 64;
pub const PLT_ENTRY_SIZE: u64 = 36;
/// `nop` (`ori 0,0,0`), the code fill between functions.
pub const NOP: u32 = 0x6000_0000;
/// How far `bl` reaches: a signed 26-bit byte offset.
pub const BRANCH_RANGE: i64 = 1 << 25;

/// Whether a relocation's addend is r30's offset into its object's `.got2`
/// (`-fPIC` code), which moves with that `.got2` when `-r` merges it: a
/// nonzero `R_PPC_PLTREL24` addend, and an inline PLT call's (`-mlongcall`,
/// `-fno-plt`) `R_PPC_PLT16_*`, `PLTSEQ` and `PLTCALL` addend of 0x8000 or
/// more. GNU ld moves only `R_PPC_PLTREL24`; its final link hides that by
/// turning inline calls to local functions into `bl`.
pub const fn got2_relative(rtype: u32, addend: i64) -> bool {
    match rtype {
        R_PPC_PLTREL24 => addend != 0,
        R_PPC_PLT16_LO | R_PPC_PLT16_HI | R_PPC_PLT16_HA | R_PPC_PLTSEQ | R_PPC_PLTCALL => addend >= 0x8000,
        _ => false,
    }
}

/// The split immediate of POWER9 `addpcis`, excluding opcode/register bits;
/// `R_PPC_REL16DX_HA` and `R_PPC64_REL16DX_HA` both write it.
#[inline]
pub const fn rel16dx_ha(value: u64) -> u32 {
    let h = ha(value) as u32;
    (h & 0xffc1) | ((h & 0x3e) << 15)
}
/// The halves of a 32-bit value as `addis`/`addi` pairs take them: `ha`
/// rounds up when the low half, added as a signed value, would borrow.
#[inline]
pub const fn lo(v: u64) -> u16 {
    v as u16
}
#[inline]
pub const fn hi(v: u64) -> u16 {
    (v >> 16) as u16
}
#[inline]
pub const fn ha(v: u64) -> u16 {
    (v.wrapping_add(0x8000) >> 16) as u16
}

/// `mflr r0; bcl 20,31,.+4; mflr r12; mtlr r0`: r12 = this address + 8, LR
/// kept. Every stub opens with it.
const SELF_ADDRESS: [u32; 4] = [0x7c08_02a6, 0x429f_0005, 0x7d88_02a6, 0x7c08_03a6];

fn store(out: &mut [u8], words: &[u32]) {
    for (chunk, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(words) {
        chunk.copy_from_slice(&word.to_be_bytes());
    }
}

/// The PLT header: `.got.plt` slots point here until bound. The entry that
/// jumped here left its slot's address in r11; the slot's index times 12 is
/// its `.rela.plt` record's offset, which glibc's `_dl_runtime_resolve`
/// takes in r11, with the link map in r12. The loader keeps its resolver in
/// `.got.plt[1]` and the link map in `.got.plt[2]`.
pub fn plt_header(plt: u64, got_plt: u64) -> [u8; PLT_HEADER_SIZE as usize] {
    // r12 = .got.plt + 12, the first slot, from the header's address + 8.
    let offset = got_plt.wrapping_add(12).wrapping_sub(plt + 8);
    let mut out = [0; PLT_HEADER_SIZE as usize];
    let mut words = [NOP; 16];
    words[..4].copy_from_slice(&SELF_ADDRESS);
    words[4..12].copy_from_slice(&[
        0x3d8c_0000 | u32::from(ha(offset)), // addis r12, r12, offset@ha
        0x398c_0000 | u32::from(lo(offset)), // addi r12, r12, offset@l
        0x7d6c_5850,                         // subf r11, r12, r11
        0x1d6b_0003,                         // mulli r11, r11, 3
        0x800c_fff8,                         // lwz r0, -8(r12)
        0x7c09_03a6,                         // mtctr r0
        0x818c_fffc,                         // lwz r12, -4(r12)
        0x4e80_0420,                         // bctr
    ]);
    store(&mut out, &words);
    out
}

/// A stub at `at` that jumps to the address held in the word at `slot`: a
/// PLT entry (its `.got.plt` slot), an IFUNC stub (its `.igot` slot), or a
/// thunk to a function bound through the PLT. r11 is left holding the
/// slot's address, which the PLT header needs.
pub fn load_stub(at: u64, slot: u64) -> [u8; PLT_ENTRY_SIZE as usize] {
    let mut out = address_stub::<Slot, _>(at, slot);
    store(
        &mut out[24..],
        &[
            0x818b_0000, // lwz r12, 0(r11)
            0x7d89_03a6, // mtctr r12
            0x4e80_0420, // bctr
        ],
    );
    out
}

/// Bytes of a range-extension thunk: mold's, without its trailing `nop`.
pub const THUNK_SIZE: u64 = 32;

/// A range-extension thunk at `at` that jumps to `target`, the callee or its
/// PLT entry, from anywhere in the address space. It computes the target in
/// r12, as GNU ld's and lld's do: r11 is live across a branch to GCC's
/// `_restgpr_N_x`/`_savegpr` helpers, which take the frame in it.
pub fn branch_stub(at: u64, target: u64) -> [u8; THUNK_SIZE as usize] {
    let mut out = address_stub::<Branch, _>(at, target);
    store(&mut out[24..], &[0x7d89_03a6, 0x4e80_0420]); // mtctr r12; bctr
    out
}

// A stub's size and scratch register are a single ABI choice. A PLT
// entry must leave the slot in r11; a direct branch must preserve r11.
trait Stub<const N: usize> {
    const SCRATCH: u32;
}
struct Slot;
struct Branch;
impl Stub<{ PLT_ENTRY_SIZE as usize }> for Slot {
    const SCRATCH: u32 = 11;
}
impl Stub<{ THUNK_SIZE as usize }> for Branch {
    const SCRATCH: u32 = 12;
}

fn address_stub<S: Stub<N>, const N: usize>(at: u64, target: u64) -> [u8; N] {
    let offset = target.wrapping_sub(at + 8);
    let rd = S::SCRATCH;
    let mut out = [0; N];
    store(&mut out, &SELF_ADDRESS);
    store(
        &mut out[16..],
        &[
            0x3c0c_0000 | (rd << 21) | u32::from(ha(offset)), // addis rd, r12, offset@ha
            0x3800_0000 | (rd << 21) | (rd << 16) | u32::from(lo(offset)), // addi rd, rd, offset@l
        ],
    );
    out
}

/// ICF's view of a relocated field: its width and the mask of the bits
/// relocation leaves alone, as a big-endian value. Branches keep their
/// opcode and AA/LK bits, conditional ones their BO/BI fields too.
pub fn icf_field(kind: u32) -> (usize, u64) {
    match kind {
        R_PPC_ADDR24 | R_PPC_REL24 | R_PPC_PLTREL24 | R_PPC_LOCAL24PC => (4, 0xfc00_0003),
        R_PPC_ADDR14
        | R_PPC_ADDR14_BRTAKEN
        | R_PPC_ADDR14_BRNTAKEN
        | R_PPC_REL14
        | R_PPC_REL14_BRTAKEN
        | R_PPC_REL14_BRNTAKEN => (4, 0xffff_0003),
        R_PPC_ADDR30 => (4, 3),
        R_PPC_REL16DX_HA => (4, 0xffe0_003e),
        R_PPC_ADDR32 | R_PPC_UADDR32 | R_PPC_REL32 | R_PPC_PLT32 | R_PPC_PLTREL32 | R_PPC_DTPREL32 | R_PPC_TPREL32 => {
            (4, 0)
        }
        R_PPC_ADDR16..=R_PPC_ADDR16_HA
        | R_PPC_GOT16..=R_PPC_GOT16_HA
        | R_PPC_UADDR16
        | R_PPC_PLT16_LO..=R_PPC_SECTOFF_HA
        | R_PPC_TPREL16..=R_PPC_TPREL16_HA
        | R_PPC_DTPREL16..=R_PPC_DTPREL16_HA
        | R_PPC_GOT_TLSGD16..=R_PPC_GOT_DTPREL16_HA
        | R_PPC_REL16..=R_PPC_REL16_HA => (2, 0),
        // TLS and inline-PLT markers carry no field.
        _ => (0, 0),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_binary_read::endian::{Be, ByteOrder};

    fn word(bytes: &[u8], index: usize) -> u32 {
        Be::get_at::<u32>(bytes, index * 4)
    }

    #[test]
    fn stubs_match_mold_encodings() {
        // mold's printf$plt at 0x210444 loading .got.plt slot 0x230714.
        let entry = load_stub(0x21_0444, 0x23_0714);
        assert_eq!(word(&entry, 4), 0x3d6c_0002);
        assert_eq!(word(&entry, 5), 0x396b_02c8);
        assert_eq!(word(&entry, 8), 0x4e80_0420);
        // Its header at 0x2103e0 with .got.plt at 0x230704.
        let header = plt_header(0x21_03e0, 0x23_0704);
        assert_eq!(word(&header, 4), 0x3d8c_0002);
        assert_eq!(word(&header, 5), 0x398c_0328);
        assert_eq!(word(&header, 15), NOP);
        // A backwards thunk borrows into the high half.
        let thunk = branch_stub(0x1_0000, 0x8000);
        assert_eq!(word(&thunk, 4), 0x3d8c_ffff);
        assert_eq!(word(&thunk, 5), 0x398c_7ff8);
        assert_eq!(word(&thunk, 6), 0x7d89_03a6);
    }

    #[test]
    fn high_adjusted_halves_carry_the_signed_low_half() {
        for v in [0u64, 0x7fff, 0x8000, 0x1_7fff, 0x1_8000, 0xffff_8000] {
            let rebuilt = (u32::from(ha(v)) << 16).wrapping_add(lo(v) as i16 as i32 as u32);
            assert_eq!(rebuilt, v as u32);
        }
        assert_eq!(hi(0x1234_8000), 0x1234);
    }

    #[test]
    fn names_follow_the_numbering() {
        assert_eq!(rtype_name(R_PPC_PLTREL24), Some("R_PPC_PLTREL24"));
        assert_eq!(rtype_name(R_PPC_REL16_HA), Some("R_PPC_REL16_HA"));
        assert_eq!(rtype_name(200), None);
    }
}
