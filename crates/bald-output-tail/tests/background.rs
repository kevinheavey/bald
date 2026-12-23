//! Exercise both ways to produce the hashes of a large .strtab.
#![cfg(target_os = "linux")]

use bald_elf_abi::Sym;
use bald_elf_types::Arch;
use bald_output_digest::{DIGEST_CHUNK, digest_chunk_partial};
use bald_output_section_headers::{TailLayout, section_names};
use bald_output_tail::{SymbolTablePlan, TailMode, TailRequest, write_tail};
use bytemuck::Zeroable;

#[test]
fn background_and_staged_hashes_match_the_complete_tail() {
    let name = vec![b'x'; DIGEST_CHUNK - 1];
    let entries = vec![(Sym::zeroed(), name.as_slice()); 64];
    let bytes = entries.len() * DIGEST_CHUNK;
    let names = section_names(&[], &[], true);
    // The first hashed chunk straddles the symbol and string tables. The
    // last has the end of the strings, the section names and the headers.
    let offset = DIGEST_CHUNK - 16;
    for (arch, stride) in [(Arch::X86_64, 24), (Arch::ArmBe, 16)] {
        let sym_size = (entries.len() + 1) * stride;
        let start = (offset + sym_size) as u64;
        let sections = || names.headers(start + bytes as u64 + 1, entries.len() as u64 + 1, false);
        let len = sections().shoff() as usize + 4 * if arch.is_32bit() { 40 } else { 64 };
        // Take the reference in an anonymous mapping. The worker must
        // preserve it as well as the translations it can discard on disk.
        let mut image = memmap2::MmapMut::map_anon(len).unwrap();
        let write = |tail: &mut [u8], pages, hash_id: bool| {
            bald_test_support_par::par(|par| {
                write_tail(
                    par,
                    TailRequest {
                        pages,
                        layout: TailLayout {
                            arch,
                            lld: false,
                            dynamic_tables: None,
                            plt_relocations: None,
                            outsecs: &[],
                            order: &[],
                            emit_relocs: &[],
                            link_order_targets: &[],
                            verneed_count: 0,
                            verdef_count: 0,
                        },
                        symbols: SymbolTablePlan {
                            local_chunks: &[],
                            global_syms: &entries,
                            local_meta: &[],
                            global_meta: &[bytes],
                            gchunk: entries.len(),
                            strip: false,
                            symtab_off: offset as u64,
                            symtab_size: sym_size as u64,
                            strtab_off: start,
                            strtab_size: bytes as u64 + 1,
                            first_global: 1,
                        },
                        sections: sections(),
                        mode: TailMode {
                            compare_reused: !hash_id,
                            hash_id,
                            tail_chunk: 1,
                            streaming_write: true,
                            giant_write: false,
                            prepared_covers_output: false,
                        },
                    },
                    tail,
                )
            })
        };
        write(&mut image[offset..], None, false).unwrap();
        let expected: Vec<_> =
            image.chunks(DIGEST_CHUNK).enumerate().skip(1).map(|(i, chunk)| digest_chunk_partial(i, chunk)).collect();
        image.fill(0xa5);
        let actual = write(&mut image[offset..], None, true).unwrap().unwrap();
        assert_eq!(actual, expected);
        let file = tempfile::tempfile().unwrap();
        file.set_len(len as u64).unwrap();
        // SAFETY: only this test can read or modify this shared file.
        let mut shared = unsafe { memmap2::MmapMut::map_mut(&file) }.unwrap();
        // SAFETY: the file and its sole mapping stay live through the last write.
        let (output, pages) = unsafe { bald_output_unmap::pages::FilePages::bind(&mut shared) };
        let actual = write(&mut output[offset..], Some(pages), true).unwrap().unwrap();
        assert!(output[offset..] == image[offset..]);
        assert_eq!(actual.len(), expected.len());
        for (i, (a, b)) in actual.iter().zip(&expected).enumerate() {
            assert_eq!(a, b, "{arch:?}, chunk {}", i + 1);
        }
        // The worker starts before header validation. An error must also
        // leave the caller free to reuse or drop the mapping immediately.
        let truncated = sections().shoff() as usize;
        assert!(
            write(&mut output[offset..truncated], Some(pages), true)
                .unwrap_err()
                .to_string()
                .contains("section-header table")
        );
    }
}
