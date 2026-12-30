//! Ad-hoc Mach-O code signing. The arm64 kernel refuses to run an unsigned
//! binary, so we embed a minimal `LC_CODE_SIGNATURE`: a SuperBlob wrapping one
//! CodeDirectory that hashes every page of the file up to the signature.
//!
//! No CMS / identity is involved (`CS_ADHOC`): the CodeDirectory's own hash is
//! the code's identity. All fields in this format are big-endian.

pub mod pages;

use anyhow::{Result, anyhow};
use bald_error::implementation::integer_context as int_context;
use bald_macho_types::{
    CODEDIRECTORY_VERSION, CS_ADHOC, CS_EXECSEG_MAIN_BINARY, CS_HASHTYPE_SHA256, CS_LINKER_SIGNED, CS_PAGE_SIZE_LOG2,
    CSMAGIC_CODEDIRECTORY, CSMAGIC_EMBEDDED_SIGNATURE, CSSLOT_CODEDIRECTORY,
};
use bald_sha256::sha256;
use rayon::prelude::*;
use std::num::TryFromIntError;

/// Fixed CodeDirectory header size for version 0x20400.
const CD_HEADER: usize = 88;
const SUPERBLOB_HEADER: usize = 12; // magic + length + count
const BLOB_INDEX: usize = 8; // type + offset

/// Number of 4 KiB code pages covering `code_limit` bytes.
pub fn n_code_slots(code_limit: u64) -> Result<usize> {
    usize::try_from(code_limit.div_ceil(1 << CS_PAGE_SIZE_LOG2))
        .map_err(|e| int_context(e, "Mach-O code-slot count exceeds usize"))
}

/// Why a signature cannot be encoded.
enum Refusal {
    Nul,
    /// A number needs more than 32 bits.
    Wide(TryFromIntError, &'static str),
    Beyond,
    Overflow,
    Hashes(usize),
}

impl Refusal {
    #[cold]
    fn error(self, code_limit: u64, file_len: usize, hashes: usize) -> anyhow::Error {
        match self {
            Self::Nul => anyhow!("Mach-O code-signature identifier contains a NUL byte"),
            Self::Wide(e, what) => int_context(e, what),
            Self::Beyond => {
                anyhow!("Mach-O CodeDirectory code limit {code_limit} exceeds the {file_len}-byte image")
            }
            Self::Overflow => anyhow!("Mach-O embedded-signature size overflows usize"),
            Self::Hashes(slots) => anyhow!("Mach-O CodeDirectory has {slots} code slots, but {hashes} page hashes"),
        }
    }
}

/// Byte size of the whole embedded signature for a given identifier and code
/// page count (nSpecialSlots = 0).
pub fn signature_size(ident: &str, n_slots: usize) -> Result<usize> {
    size(ident.as_bytes(), n_slots).map(|sizes| sizes.total as usize).map_err(|refusal| refusal.error(0, 0, 0))
}

/// Every length that the headers hold.
struct Sizes {
    slots: u32,
    directory: u32,
    total: u32,
}

// Keep the sizes and bytes apart from the formatted errors, so that the Lean
// proof can follow them. `verification/aeneas/MachoSeal.lean` compares them
// with the reference linker's signature.
fn size(ident: &[u8], n_slots: usize) -> Result<Sizes, Refusal> {
    if ident.contains(&0) {
        return Err(Refusal::Nul);
    }
    let hashes = n_slots.checked_mul(32).ok_or(Refusal::Overflow)?;
    let directory = (CD_HEADER + 1).checked_add(ident.len()).ok_or(Refusal::Overflow)?;
    let directory = directory.checked_add(hashes).ok_or(Refusal::Overflow)?;
    let total = directory.checked_add(SUPERBLOB_HEADER + BLOB_INDEX).ok_or(Refusal::Overflow)?;
    Ok(Sizes {
        directory: u32::try_from(directory).map_err(|e| Refusal::Wide(e, "Mach-O CodeDirectory exceeds 4 GiB"))?,
        slots: u32::try_from(n_slots).map_err(|e| Refusal::Wide(e, "Mach-O code-slot count exceeds u32"))?,
        total: u32::try_from(total).map_err(|e| Refusal::Wide(e, "Mach-O embedded signature exceeds 4 GiB"))?,
    })
}

// SHA-256 of a complete 4 KiB zero page. Alignment padding can fill many
// identical code-signature slots; verify this constant with the general hash.
const ZERO_PAGE_HASH: [u8; 32] = [
    0xad, 0x7f, 0xac, 0xb2, 0x58, 0x6f, 0xc6, 0xe9, 0x66, 0xc0, 0x04, 0xd7, 0xd1, 0xd1, 0x6b, 0x02, 0x4f, 0x58, 0x05,
    0xff, 0x7c, 0xb4, 0x7c, 0x7a, 0x85, 0xda, 0xbd, 0x8b, 0x48, 0x89, 0x2c, 0xa7,
];

/// Hash a code-signature page, reusing the digest of full zero padding pages.
/// Partial pages still hash exactly their actual length.
pub fn code_page_hash(bytes: &[u8]) -> [u8; 32] {
    if bytes.len() == 4096 {
        let words = bytes.as_chunks::<8>().0;
        // Reject ordinary data pages before scanning padding.
        if words[0] == [0; 8]
            && words[256] == [0; 8]
            && words[511] == [0; 8]
            && words.iter().all(|word| *word == [0; 8])
        {
            return ZERO_PAGE_HASH;
        }
    }
    sha256(bytes)
}

/// Whether a page is short or may be padding, both of which are left to
/// `code_page_hash`.
fn hashed_alone(page: &[u8]) -> bool {
    if page.len() != 4096 {
        return true;
    }
    let words = page.as_chunks::<8>().0;
    words[0] == [0; 8] && words[256] == [0; 8] && words[511] == [0; 8]
}

/// `code_page_hash` of each of `pages`, two at a time. A page waits for the
/// next one that has to be hashed.
pub fn code_page_hashes<'a>(hashes: &mut [[u8; 32]], pages: impl IntoIterator<Item = &'a [u8]>) {
    let mut waiting: Option<(usize, &[u8])> = None;
    let mut index = 0;
    #[expect(clippy::explicit_counter_loop, reason = "the Lean proof counts the pages itself")]
    for page in pages {
        if index >= hashes.len() {
            break;
        }
        if hashed_alone(page) {
            hashes[index] = code_page_hash(page);
        } else if let Some((other, first)) = waiting {
            let pair = bald_sha256::sha256_pair([first, page]);
            hashes[other] = pair[0];
            hashes[index] = pair[1];
            waiting = None;
        } else {
            waiting = Some((index, page));
        }
        index += 1;
    }
    if let Some((other, page)) = waiting {
        hashes[other] = sha256(page);
    }
}

/// How many pages a thread hashes at a time.
pub const HASH_RUN: usize = 16;

/// SHA-256 of each code-signature page of `file`, in slot order. The pages
/// are independent, so they are hashed in parallel.
pub fn page_hashes(par: &bald_par::Par, file: &[u8]) -> Vec<[u8; 32]> {
    let page = 1usize << CS_PAGE_SIZE_LOG2;
    par.chunks(file, page).map(code_page_hash).collect()
}

/// `page_hashes`, each thread hashing pages in pairs.
pub fn paired_page_hashes(par: &bald_par::Par, file: &[u8]) -> Vec<[u8; 32]> {
    let page = 1usize << CS_PAGE_SIZE_LOG2;
    let mut hashes = vec![[0; 32]; file.len().div_ceil(page)];
    par.chunks_mut(&mut hashes, HASH_RUN)
        .zip(par.chunks(file, HASH_RUN * page))
        .for_each(|(hashes, run)| code_page_hashes(hashes, run.chunks(page)));
    hashes
}

/// Rehash the pages overlapping `range` after an in-place edit of `file`.
pub fn rehash_pages(file: &[u8], hashes: &mut [[u8; 32]], range: std::ops::Range<usize>) {
    let page = 1usize << CS_PAGE_SIZE_LOG2;
    for index in range.start / page..range.end.div_ceil(page) {
        let end = ((index + 1) * page).min(file.len());
        hashes[index] = code_page_hash(&file[index * page..end]);
    }
}

/// Build the embedded signature blob. `file` is the output up to `code_limit`
/// (its bytes are hashed by page). `exec_base`/`exec_limit` describe the
/// executable segment; `main_binary` sets CS_EXECSEG_MAIN_BINARY.
#[cfg(test)]
fn build(
    par: &bald_par::Par,
    ident: &str,
    file: &[u8],
    code_limit: u64,
    exec_base: u64,
    exec_limit: u64,
    main_binary: bool,
) -> Result<Vec<u8>> {
    let limit = usize::try_from(code_limit)
        .map_err(|e| int_context(e, "Mach-O CodeDirectory code limit exceeds usize"))?
        .min(file.len());
    build_with_hashes(
        ident,
        file.len(),
        code_limit,
        exec_base,
        exec_limit,
        main_binary,
        &page_hashes(par, &file[..limit]),
    )
}

/// `build`, with `hashes` the `page_hashes` of `file` up to `code_limit`.
pub fn build_with_hashes(
    ident: &str,
    file_len: usize,
    code_limit: u64,
    exec_base: u64,
    exec_limit: u64,
    main_binary: bool,
    hashes: &[[u8; 32]],
) -> Result<Vec<u8>> {
    encode(ident.as_bytes(), file_len, code_limit, exec_base, exec_limit, main_binary, hashes)
        .map_err(|refusal| refusal.error(code_limit, file_len, hashes.len()))
}

fn encode(
    ident: &[u8],
    file_len: usize,
    code_limit: u64,
    exec_base: u64,
    exec_limit: u64,
    main_binary: bool,
    hashes: &[[u8; 32]],
) -> Result<Vec<u8>, Refusal> {
    let limit =
        u32::try_from(code_limit).map_err(|e| Refusal::Wide(e, "Mach-O CodeDirectory code limit exceeds 4 GiB"))?;
    if code_limit > file_len as u64 {
        return Err(Refusal::Beyond);
    }
    let n_slots = limit.div_ceil(1 << CS_PAGE_SIZE_LOG2) as usize;
    let Sizes { slots, directory, total } = size(ident, n_slots)?;
    if hashes.len() != n_slots {
        return Err(Refusal::Hashes(n_slots));
    }
    // `size` checked that the longer directory length fits.
    let hash_offset = CD_HEADER as u32 + ident.len() as u32 + 1;

    let mut out = Vec::with_capacity(total as usize);
    // The SuperBlob, with one blob.
    push(&mut out, &CSMAGIC_EMBEDDED_SIGNATURE.to_be_bytes());
    push(&mut out, &total.to_be_bytes());
    push(&mut out, &1u32.to_be_bytes());
    push(&mut out, &CSSLOT_CODEDIRECTORY.to_be_bytes());
    push(&mut out, &((SUPERBLOB_HEADER + BLOB_INDEX) as u32).to_be_bytes());

    // The CodeDirectory. Its offsets are relative to its own start.
    push(&mut out, &CSMAGIC_CODEDIRECTORY.to_be_bytes());
    push(&mut out, &directory.to_be_bytes());
    push(&mut out, &CODEDIRECTORY_VERSION.to_be_bytes());
    push(&mut out, &(CS_ADHOC | CS_LINKER_SIGNED).to_be_bytes());
    push(&mut out, &hash_offset.to_be_bytes());
    push(&mut out, &(CD_HEADER as u32).to_be_bytes());
    push(&mut out, &0u32.to_be_bytes()); // nSpecialSlots
    push(&mut out, &slots.to_be_bytes());
    push(&mut out, &limit.to_be_bytes());
    push(&mut out, &[32, CS_HASHTYPE_SHA256, 0, CS_PAGE_SIZE_LOG2]); // hashSize, hashType, platform, pageSize
    push(&mut out, &[0; 24]); // spare2, scatterOffset, teamOffset, spare3, codeLimit64
    push(&mut out, &exec_base.to_be_bytes());
    push(&mut out, &exec_limit.to_be_bytes());
    let flags = if main_binary { CS_EXECSEG_MAIN_BINARY } else { 0 };
    push(&mut out, &flags.to_be_bytes());
    push(&mut out, ident);
    push(&mut out, &[0]);
    push(&mut out, hashes.as_flattened());
    Ok(out)
}

#[inline(always)]
fn push(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(bytes);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn padding_page_hash_matches_sha256_and_checks_every_byte() {
        let mut page = vec![0; 4096];
        assert_eq!(code_page_hash(&page), sha256(&page));
        for index in [0, 7, 8, 1023, 2048, 3000, 4088, 4095] {
            page[index] = 1;
            assert_eq!(code_page_hash(&page), sha256(&page), "byte {index}");
            page[index] = 0;
        }
        for size in [0, 1, 4095, 4097, 8192] {
            let bytes = vec![0; size];
            assert_eq!(code_page_hash(&bytes), sha256(&bytes), "length {size}");
        }
    }

    #[test]
    fn pairs_of_pages_hash_as_single_pages() {
        // Runs of pages end after an odd number of them, with padding pages between.
        let mut file: Vec<u8> = (0..4096 * 37 + 5).map(|i| (i * 31 / 7) as u8).collect();
        for page in [0, 3, 4, 16, 36] {
            file[page * 4096..][..4096].fill(0);
        }
        file[4096 * 16 + 9] = 1;
        bald_test_support_par::par(|par| {
            for len in [0, 5, 4096, 4096 * 16, 4096 * 17 + 1, file.len()] {
                assert_eq!(paired_page_hashes(par, &file[..len]), page_hashes(par, &file[..len]), "{len}");
            }
        });
    }

    #[test]
    fn rejects_code_limit_beyond_image() {
        let error = bald_test_support_par::par(|par| build(par, "a.out", &[0; 8], 9, 0, 8, true)).unwrap_err();
        assert!(error.to_string().contains("exceeds the 8-byte image"));
    }

    #[test]
    fn rejects_code_limit_beyond_format() {
        let error = bald_test_support_par::par(|par| build(par, "a.out", &[], u64::from(u32::MAX) + 1, 0, 0, true))
            .unwrap_err();
        assert!(error.to_string().contains("code limit exceeds 4 GiB"));
    }

    #[test]
    fn rejects_nul_in_identifier() {
        let error = signature_size("bad\0name", 1).unwrap_err();
        assert!(error.to_string().contains("contains a NUL byte"));
    }

    #[test]
    fn rejects_overflowing_slot_storage() {
        let error = signature_size("a.out", usize::MAX).unwrap_err();
        assert!(error.to_string().contains("overflows usize"));
    }

    #[test]
    fn builds_expected_number_of_hashes() {
        let file = vec![0xa5; 4097];
        let signature = bald_test_support_par::par(|par| build(par, "a.out", &file, 4097, 0, 4097, true)).unwrap();
        assert_eq!(signature.len(), signature_size("a.out", 2).unwrap());
    }
}
