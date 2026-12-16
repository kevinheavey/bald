//! Differential input to verification/RelrFileReplay.lean. Retain the
//! complete image across attempts and expose the actual ordered queue
//! before executing it. Every snapshot includes the obsolete tables.
#![cfg(not(kani))]

pub mod support;

use bald_elf_replace_elf::{Rela, Writes};
use bald_elf_replace_image::Image;
use bald_elf_replace_relr::{relatives, rewrite};
use bald_elf_replace_spans::cursor::Area;
use bald_elf_replace_state::State;
use bald_elf_types::{Arch, R_X86_64_64, R_X86_64_RELATIVE as RELATIVE};
use bald_par::Par;
use std::fmt::Write;
use support::image::{BASE, FIRST, METADATA, SECOND, fixture};

fn csv(values: impl IntoIterator<Item = u64>) -> String {
    values.into_iter().map(|v| v.to_string()).collect::<Vec<_>>().join(",")
}

fn records(rs: &[Rela]) -> String {
    csv(rs.iter().flat_map(|r| [r.offset, u64::from(r.kind), u64::from(r.sym), r.addend as u64]))
}

// Encode every byte, including guards, unmodified ELF headers and padding.
// The independent replay expands the runs to the exact original file length.
fn snapshot(file: &[u8]) -> String {
    csv(file.chunk_by(|a, b| a == b).flat_map(|run| [run.len() as u64, u64::from(run[0])]))
}

struct History {
    file: Vec<u8>,
    output: String,
}

impl History {
    fn apply(&mut self, par: &Par, at: usize, cap: usize, gone: &[u64], edits: &[Rela]) {
        let address = METADATA + at as u64;
        let area = Area::new(address, at as u64, 0, cap as u64).unwrap();
        let mut state = State { relr: area, ..State::default() };
        let mut writes = Writes::default();
        let image = Image::parse(&self.file, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
        let removed = |site| gone.contains(&site);
        let outcome = rewrite(&image, &mut state, &removed, edits, RELATIVE, true, &mut writes);
        drop(image);
        let (report, residual) = match outcome {
            Ok((residual, Some((vaddr, offset, size)))) => {
                assert_eq!((vaddr, offset, size), (address, at as u64, state.relr.used()));
                (format!("published,{size}"), records(&residual))
            }
            Ok((_, None)) => panic!("the dynamic tags disappeared"),
            Err(error) => {
                assert!(writes.bytes.is_empty());
                assert_eq!(state.relr, area);
                let status = match error.as_str() {
                    "the packed relocations' room is full" => "tooLarge",
                    "a packed relocation is outside the file" => "unmapped",
                    _ => panic!("unexpected reason for refusing edit: {error}"),
                };
                (status.to_owned(), String::new())
            }
        };
        let queued = csv(writes
            .bytes
            .iter()
            .flat_map(|(at, bytes)| [*at, bytes.len() as u64].into_iter().chain(bytes.iter().copied().map(u64::from))));
        writes.store_in(par, &mut self.file).unwrap();
        let reopened = Image::parse(&self.file, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
        let live = records(&relatives(&reopened, RELATIVE));
        let args = csv(gone.iter().copied());
        let rows = records(edits);
        let bytes = snapshot(&self.file);
        writeln!(self.output, "{address},{cap}|{args}|{rows}|{report}|{queued}|{residual}|{live}|{bytes}").unwrap();
    }
}

fn packed(offset: u64, addend: i64) -> Rela {
    Rela { offset, addend, kind: RELATIVE, sym: 0 }
}

#[test]
#[ignore = "consumed by scripts/check-relr-proof.sh"]
#[allow(clippy::disallowed_methods, reason = "test entry point for the production write queue")]
fn emit_file_history() {
    let table = support::emit(Arch::X86_64, &[BASE, (1 << 63) | 3], 4);
    let file = fixture(&table);
    let mut h = History { output: snapshot(&file) + "\n", file };
    let sites =
        [0, 8, 16, 504, 512, 520, 1016, 1024, 1032, 1536, 2048, 2058, 2066, 4094, 4102, 6144, 8184].map(|i| BASE + i);
    let duplicates = [packed(BASE, -1), packed(BASE + 8, i64::MIN), packed(BASE, i64::MAX)];
    let mixed = [
        packed(BASE + 2058, -3),
        packed(BASE + 1, 9),
        Rela { kind: R_X86_64_64, ..packed(BASE, 88) },
        Rela { sym: 1, ..packed(BASE + 2058, 90) },
        packed(BASE + 2066, 127),
    ];
    Par::enter(|par| {
        // Partial overlap with the previous table in both directions.
        h.apply(par, FIRST + 8, 15, &[], &duplicates);
        h.apply(par, FIRST + 8, 16, &[], &duplicates);
        h.apply(par, FIRST, 128, &[], &mixed);
        h.apply(par, SECOND, 128, &[], &[packed(BASE + 8, 9), packed(0x7000, 0)]);
        h.apply(par, SECOND, 0, &sites, &[]);
        h.apply(par, SECOND, 8, &[], &[packed(BASE + 8184, -1)]);
        h.apply(par, SECOND, 128, &[], &mixed);
        h.apply(par, FIRST, 0, &sites, &[]);
        // Include an unaligned residue change, the final in-file field,
        // overwritten rows and foreign records interleaved with removals.
        for i in 0..40 {
            let p = sites[i % sites.len()];
            let q = sites[(i * 7 + 4) % sites.len()];
            let gone = [sites[(i + 1) % sites.len()], q];
            let mut rows = vec![packed(p, -7), packed(q, i as i64), mixed[i % mixed.len()], packed(p, !(i as i64))];
            if i % 8 == 3 {
                rows.push(packed(0x7000, 8));
            }
            let cap = if i % 8 == 5 { 1 } else { 256 };
            h.apply(par, [FIRST, FIRST + 8, SECOND, SECOND + 8][i % 4], cap, &gone, &rows);
        }
    });
    std::fs::write(std::env::var_os("RELR_FILE_HISTORY").expect("missing replay path"), h.output).unwrap();
}
