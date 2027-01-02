use bald_elf_abi::Sym;
use bald_elf_types::{Arch, SHN_XINDEX, STT_TLS};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_output_section_headers::{TailLayout, section_names};
use bald_output_tail::{SymbolTablePlan, TailMode, TailRequest, write_tail};
use bald_test_support_output_section::section;

fn render(arch: Arch, entries: &[(Sym, &[u8])], extended: bool, reused: bool, tail: &mut [u8]) -> anyhow::Result<()> {
    let fixture = [section(b"x", 0, 1, 0, 1, 0)];
    let count = if extended { usize::from(bald_elf_types::SHN_LORESERVE) } else { 0 };
    let order = vec![OutputSectionId::from_u32(0); count];
    render_tables(arch, entries, &[entries.len() / 3; 2], (&fixture, &order), (false, true), reused, tail)?;
    Ok(())
}

fn render_tables(
    arch: Arch,
    entries: &[(Sym, &[u8])],
    local_sizes: &[usize],
    (outsecs, order): (&[OutputSection], &[OutputSectionId]),
    (strip, no_shdrs): (bool, bool),
    reused: bool,
    tail: &mut [u8],
) -> anyhow::Result<(usize, bool)> {
    let stride = if arch.is_32bit() { 16 } else { 24 };
    let symbol_bytes = if strip { 0 } else { (entries.len() + 1) * stride };
    let string_bytes = usize::from(!strip) + entries.iter().map(|(_, name)| name.len() + 1).sum::<usize>();
    let strings_end = (symbol_bytes + string_bytes) as u64;
    let names = section_names(outsecs, order, !strip);
    let sections = names.headers(strings_end, (symbol_bytes / stride) as u64, no_shdrs);
    let geometry = (sections.shoff() as usize, sections.has_symtab_shndx());
    let mut globals = entries;
    let locals: Vec<_> = local_sizes.iter().map(|&n| globals.split_off(..n).unwrap()).collect();
    let totals = |entries: &[(Sym, &[u8])]| entries.iter().map(|(_, name)| name.len() + 1).sum();
    let local_meta: Vec<_> = locals.iter().copied().map(totals).collect();
    let locals: Vec<_> = locals.into_iter().map(bald_layout_locals::LocalChunk::Full).collect();
    let global_meta: Vec<_> = globals.chunks(2).map(totals).collect();
    bald_test_support_par::par(|par| {
        write_tail(
            par,
            TailRequest {
                pages: None,
                layout: TailLayout {
                    arch,
                    lld: false,
                    dynamic_tables: None,
                    plt_relocations: None,
                    outsecs,
                    order,
                    emit_relocs: &[],
                    link_order_targets: &[],
                    verneed_count: 0,
                    verdef_count: 0,
                },
                symbols: SymbolTablePlan {
                    local_chunks: &locals,
                    global_syms: globals,
                    local_meta: &local_meta,
                    global_meta: &global_meta,
                    gchunk: globals.len().min(2),
                    strip,
                    symtab_off: 0,
                    symtab_size: symbol_bytes as u64,
                    strtab_off: symbol_bytes as u64,
                    strtab_size: string_bytes as u64,
                    first_global: (entries.len() - globals.len()) as u32 + 1,
                },
                sections,
                mode: TailMode {
                    compare_reused: reused,
                    hash_id: false,
                    tail_chunk: 0,
                    streaming_write: false,
                    giant_write: false,
                    prepared_covers_output: false,
                },
            },
            tail,
        )
    })?;
    Ok(geometry)
}

// Independent ELF field encoding, including the SHN_XINDEX side table.
fn expected(arch: Arch, entries: &[(Sym, &[u8])], extended: bool) -> Vec<u8> {
    fn put(out: &mut Vec<u8>, value: u64, width: usize, big: bool) {
        if big {
            out.extend_from_slice(&value.to_be_bytes()[8 - width..]);
        } else {
            out.extend_from_slice(&value.to_le_bytes()[..width]);
        }
    }
    let narrow = arch.is_32bit();
    let big = arch.big_endian();
    let mut out = vec![0; if narrow { 16 } else { 24 }];
    let mut names = vec![0];
    for &(symbol, name) in entries {
        put(&mut out, names.len() as u64, 4, big);
        if narrow {
            put(&mut out, symbol.st_value as u32 as u64, 4, big);
            put(&mut out, symbol.st_size, 4, big);
        }
        out.extend_from_slice(&[symbol.st_info, symbol.st_other]);
        put(&mut out, symbol.st_shndx as u64, 2, big);
        if !narrow {
            put(&mut out, symbol.st_value, 8, big);
            put(&mut out, symbol.st_size, 8, big);
        }
        names.extend_from_slice(name);
        names.push(0);
    }
    out.extend_from_slice(&names);
    if extended {
        out.resize(out.len().next_multiple_of(4), 0);
        out.extend_from_slice(&[0; 4]);
        for &(symbol, _) in entries {
            put(&mut out, if symbol.st_shndx == SHN_XINDEX { symbol.st_name as u64 } else { 0 }, 4, big);
        }
    }
    out.extend_from_slice(&[0xa5; 23]);
    out
}

#[test]
fn symbol_units_preserve_exact_bytes_across_formats_offsets_and_reuse() {
    let names: Vec<Vec<u8>> = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 31, 32, 33, 47, 48, 49, 63, 64, 65, 129]
        .into_iter()
        .map(|n| (0..n).map(|i| (i % 251) as u8).collect())
        .collect();
    for arch in [Arch::X86_64, Arch::S390x, Arch::X86, Arch::ArmBe] {
        for extended in [false, true] {
            let entries: Vec<_> = names
                .iter()
                .enumerate()
                .map(|(index, name)| {
                    (
                        Sym {
                            st_name: 0x1234_5678,
                            st_info: if index == 1 { STT_TLS } else { 2 },
                            st_other: 3,
                            st_shndx: if extended && index % 2 == 0 { SHN_XINDEX } else { 5 },
                            st_value: if index == 1 {
                                (-32768i64) as u64
                            } else if arch.is_32bit() {
                                u32::MAX as u64
                            } else {
                                u64::MAX
                            },
                            st_size: if arch.is_32bit() { u32::MAX as u64 } else { u64::MAX },
                        },
                        name.as_slice(),
                    )
                })
                .collect();
            let wanted = expected(arch, &entries, extended);
            // A one-byte prefix also proves the packed ELF64 destination is unaligned-safe.
            let mut backing = vec![0xa5; wanted.len() + 1];
            render(arch, &entries, extended, false, &mut backing[1..]).unwrap();
            assert_eq!(backing[0], 0xa5);
            assert_eq!(&backing[1..], wanted, "{arch:?} extended={extended}");
            render(arch, &entries, extended, true, &mut backing[1..]).unwrap();
            assert_eq!(&backing[1..], wanted, "reused {arch:?} extended={extended}");
            let stride = if arch.is_32bit() { 16 } else { 24 };
            backing[1 + stride + stride - 1] ^= 0x80; // First real symbol, after the null entry.
            render(arch, &entries, extended, true, &mut backing[1..]).unwrap();
            assert_eq!(&backing[1..], wanted, "changed symbol reuse {arch:?} extended={extended}");
            let first_name = 1 + (entries.len() + 1) * stride + 2;
            backing[first_name] ^= 0x40; // First nonempty name, after the leading/empty NULs.
            render(arch, &entries, extended, true, &mut backing[1..]).unwrap();
            assert_eq!(&backing[1..], wanted, "changed name reuse {arch:?} extended={extended}");
        }
    }
}

#[test]
fn local_groups_and_global_chunks_preserve_all_three_tables() {
    let fixture = [section(b"x", 0, 1, 0, 1, 0)];
    let order = vec![OutputSectionId::from_u32(0); usize::from(bald_elf_types::SHN_LORESERVE)];
    // Two large files. The first can split with a short final run.
    // The second has a whole run of empty section names. They still
    // own their string offsets because the file also has named entries.
    const RUN: usize = 1 << 15;
    let mut sizes = vec![1; 130];
    sizes.extend([0, 2, 2 * RUN + 5, 0, 1]);
    let mixed = sizes.iter().sum::<usize>();
    sizes.extend([2 * RUN + 1, 4]);
    let count = sizes.iter().sum::<usize>();
    let long = vec![b'x'; 17_000];
    let entries: Vec<_> = (0..count + 7)
        .map(|i| {
            let empty = (mixed + RUN..mixed + 2 * RUN).contains(&i);
            let sym = Sym {
                st_name: 0x10000 + i as u32,
                st_info: if empty { bald_elf_types::STT_SECTION } else { 2 },
                st_other: 0,
                st_shndx: if i % 3 == 0 { SHN_XINDEX } else { 4 },
                st_value: i as u64,
                st_size: 1,
            };
            let name: &[u8] = if i == 432 {
                long.as_slice()
            } else if empty {
                b""
            } else {
                b"sym"
            };
            (sym, name)
        })
        .collect();
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |_| {
            for arch in [Arch::X86_64, Arch::ArmBe] {
                for entries in [&entries[..count], &entries[..]] {
                    let wanted = expected(arch, entries, true);
                    let mut tail = vec![0xa5; wanted.len()];
                    for reused in [false, true] {
                        if reused {
                            // Force one rewrite after several unchanged units.
                            let stride = if arch.is_32bit() { 16 } else { 24 };
                            tail[65 * stride] ^= 1;
                            // A retained non-extended entry needs a zero index
                            // even if its symbol and name are unchanged.
                            let end = (entries.len() + 1) * stride
                                + 1
                                + entries.iter().map(|(_, name)| name.len() + 1).sum::<usize>();
                            tail[end.next_multiple_of(4) + 2 * 4] = 0xff;
                        }
                        render_tables(arch, entries, &sizes, (&fixture, &order), (false, true), reused, &mut tail)
                            .unwrap();
                        assert!(tail == wanted, "{arch:?}, workers={workers}, reused={reused}");
                    }
                }
            }
        });
    }
}

#[test]
fn elf32_fallback_retains_value_and_size_overflow_checks() {
    for arch in [Arch::X86, Arch::ArmBe] {
        for (value, size) in [(u32::MAX as u64 + 1, 0), (0, u32::MAX as u64 + 1)] {
            let symbol = Sym { st_name: 0, st_info: 2, st_other: 0, st_shndx: 1, st_value: value, st_size: size };
            let entries = [(symbol, b"name".as_slice())];
            let mut tail = vec![0xa5; expected(arch, &entries, false).len()];
            assert!(render(arch, &entries, false, false, &mut tail).is_err());
        }
    }
}

#[test]
fn unnamed_section_units_preserve_empty_file_scope_name_offsets() {
    use bald_elf_types::{SHN_ABS, STT_FILE, STT_SECTION};
    for arch in [Arch::X86_64, Arch::S390x, Arch::X86, Arch::ArmBe] {
        for extended in [false, true] {
            let file = Sym { st_name: 0, st_info: STT_FILE, st_other: 0, st_shndx: SHN_ABS, st_value: 0, st_size: 0 };
            let section = Sym {
                st_name: 0x12345,
                st_info: STT_SECTION,
                st_other: 0,
                st_shndx: if extended { SHN_XINDEX } else { 7 },
                st_value: 0x4321,
                st_size: 0,
            };
            // render() produces two three-entry local units, followed by
            // named globals and a single-entry empty FILE scope unit.
            let entries = [
                (file, b"".as_slice()),
                (file, b""),
                (file, b""),
                (section, b""),
                (section, b""),
                (section, b""),
                (file, b"first"),
                (file, b"second"),
                (file, b""),
            ];
            let stride = if arch.is_32bit() { 16 } else { 24 };
            let mut wanted = expected(arch, &entries, extended);
            for index in 3..6 {
                wanted[(index + 1) * stride..(index + 1) * stride + 4].fill(0);
            }
            let mut actual = vec![0xa5; wanted.len()];
            for reused in [false, true] {
                render(arch, &entries, extended, reused, &mut actual).unwrap();
                assert_eq!(actual, wanted, "{arch:?} extended={extended} reused={reused}");
            }
            // Reuse must repair a stale zero FILE name offset, while the
            // section unit's zero names and extended identities stay intact.
            actual[stride..stride + 4].fill(0);
            render(arch, &entries, extended, true, &mut actual).unwrap();
            assert_eq!(actual, wanted, "repaired FILE scope {arch:?} extended={extended}");
        }
    }
}

#[test]
fn retained_section_symbols_have_no_name_in_every_encoding_and_reuse_path() {
    for arch in [Arch::X86_64, Arch::S390x, Arch::X86, Arch::ArmBe] {
        for extended in [false, true] {
            let symbol = Sym {
                st_name: 0x1234,
                st_info: bald_elf_types::STT_SECTION,
                st_other: 0,
                st_shndx: if extended { SHN_XINDEX } else { 5 },
                st_value: 0x400000,
                st_size: 0,
            };
            let entries = [(symbol, b"".as_slice()), (symbol, b"".as_slice())];
            let mut wanted = expected(arch, &entries, extended);
            let stride = if arch.is_32bit() { 16 } else { 24 };
            for index in 1..=entries.len() {
                wanted[index * stride..index * stride + 4].fill(0);
            }
            let mut actual = vec![0xa5; wanted.len()];
            render(arch, &entries, extended, false, &mut actual).unwrap();
            assert_eq!(actual, wanted, "{arch:?} extended={extended}");
            render(arch, &entries, extended, true, &mut actual).unwrap();
            assert_eq!(actual, wanted, "reused {arch:?} extended={extended}");
        }
    }
}

#[test]
fn headers_use_their_own_offsets_for_equal_length_name_tables() {
    use bald_elf_types::{SHN_LORESERVE, SHT_PROGBITS};
    let threshold = usize::from(SHN_LORESERVE);
    for (count, strip) in [(2, true), (threshold - 1, false), (threshold, false), (threshold, true)] {
        let extended = count >= threshold && !strip;
        let mut order = vec![OutputSectionId::from_u32(1); count];
        order[0] = OutputSectionId::from_u32(0);
        // Keep the table length fixed while moving the second name.
        for (first, second) in [(b"a".as_slice(), b"bcd".as_slice()), (b"abc", b"d")] {
            let outputs = [
                section(first, 0, SHT_PROGBITS, 0, 1, 0),
                section(second, 0, SHT_PROGBITS, 0, 1, 0),
                section(b"", 0, SHT_PROGBITS, 0, 1, 0),
            ];
            order[2..].fill(OutputSectionId::from_u32(2));
            let mut names = vec![0];
            names.extend_from_slice(first);
            names.push(0);
            let second_offset = names.len() as u32;
            names.extend_from_slice(second);
            names.resize(names.len() + count - 1, 0);
            if !strip {
                names.extend_from_slice(b".symtab\0.strtab\0");
                if extended {
                    names.extend_from_slice(b".symtab_shndx\0");
                }
            }
            let last_offset = names.len() as u32;
            names.extend_from_slice(b".shstrtab\0");
            // ELF64 null symbol, empty string and optional aligned SHNDX word.
            let start = if strip {
                0
            } else if extended {
                32
            } else {
                25
            };
            let shoff = (start + names.len()).next_multiple_of(8);
            let headers = count + if strip { 2 } else { 4 } + usize::from(extended);
            let mut tail = vec![0xa5; shoff + headers * 64];
            let geometry =
                render_tables(Arch::X86_64, &[], &[], (&outputs, &order), (strip, false), false, &mut tail).unwrap();
            assert_eq!(geometry, (shoff, extended));
            assert_eq!(&tail[start..start + names.len()], names);
            let header = |index: usize| &tail[shoff + index * 64..shoff + (index + 1) * 64];
            for (index, offset) in [(1, 1u32), (2, second_offset)] {
                let mut expected = [0; 64];
                expected[..4].copy_from_slice(&offset.to_le_bytes());
                expected[4..8].copy_from_slice(&SHT_PROGBITS.to_le_bytes());
                expected[48] = 1;
                assert_eq!(header(index), expected);
            }
            assert_eq!(&header(headers - 1)[..4], &last_offset.to_le_bytes());
            if extended {
                assert_eq!(&header(headers - 2)[4..8], &bald_elf_types::SHT_SYMTAB_SHNDX.to_le_bytes());
            }
        }
    }
}
