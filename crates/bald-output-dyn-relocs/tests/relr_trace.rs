//! Produce the input to verification/RelrTrace.lean. Each line records the
//! operation, options, payload, decision, tag presence, bytes and observations.
//! Lean replays the first three fields and checks the last four.
#![cfg(not(kani))]

pub mod support;

use bald_elf_relr::{WordSize, encode};
use bald_elf_replace_elf::Rela;
use bald_elf_types::{Arch, R_X86_64_RELATIVE};
use bald_layout_records::relr::{EntrySize, RelrPass, ReservedTable, settle};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use support::image::{BASE, absent, patch};

fn csv(items: impl IntoIterator<Item = impl std::fmt::Display>) -> String {
    items.into_iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
}

struct Trace<'a> {
    output: &'a mut String,
    arch: Arch,
    big: bool,
    table: Option<Vec<u8>>,
    seed: u64,
    fields: BTreeMap<u64, u64>,
    watched: BTreeSet<u64>,
}

impl Trace<'_> {
    // Apply the payload before any residual RELA records. Keep the visit
    // count as well as the loaded value so a repeated site is observable.
    fn record(&mut self, request: String, result: &str) {
        let width = self.arch.word_size();
        let table = self.table.as_deref().unwrap_or_default();
        let mut visits = BTreeMap::<u64, u64>::new();
        let mut cursor = 0u128;
        for entry in table.chunks_exact(width as usize) {
            let word = bald_elf_byteorder::read(entry, 0, width as usize, self.big).unwrap();
            if word & 1 == 0 {
                *visits.entry(word).or_default() += 1;
                cursor = u128::from(word) + u128::from(width);
            } else {
                for bit in 1..8 * width {
                    if word >> bit & 1 == 1 {
                        *visits.entry(u64::try_from(cursor).unwrap()).or_default() += 1;
                    }
                    cursor += u128::from(width);
                }
            }
        }
        assert!(visits.keys().all(|p| self.watched.contains(p)));
        let mask = u64::MAX >> (64 - width * 8);
        let observations = self.watched.iter().flat_map(|&site| {
            let raw = self.fields.get(&site).copied().unwrap_or_else(|| self.seed.wrapping_add(site)) & mask;
            let count = visits.get(&site).copied().unwrap_or_default();
            let loaded = raw.wrapping_sub(256 * count) & mask;
            [raw, count, loaded]
        });
        let present = u8::from(self.table.is_some());
        writeln!(self.output, "{request}|{result}|{present}|{}|{}", csv(table), csv(observations)).unwrap();
    }

    #[allow(clippy::disallowed_methods, reason = "test entry point for the production byte swap")]
    fn layout(&mut self, sites: &[u64], slots: usize, fit: bool, seed: u64) {
        let request = format!("layout|{slots},{},{seed}|{}", u8::from(fit), csv(sites));
        self.watched.extend(sites);
        let size = EntrySize::of(self.arch);
        let words = encode(&mut sites.to_vec(), if size.bytes() == 4 { WordSize::Four } else { WordSize::Eight });
        let reservation = ReservedTable { bytes: slots as u64 * size.bytes(), words };
        let mut hint = 0;
        match settle(&mut hint, Some(reservation), size, fit) {
            RelrPass::Retry => self.record(request, &format!("retry,{hint}")),
            RelrPass::Ready(None) => unreachable!(),
            RelrPass::Ready(Some(settled)) => {
                let mut bytes = vec![0xa5; slots * size.bytes() as usize];
                support::write_settled(self.arch, Some(settled.as_view()), 0, hint, &mut bytes).unwrap();
                if self.big {
                    bald_par::Par::enter(|par| bald_elf_byteorder::swap_words(par, &mut bytes, size.bytes() as usize));
                }
                self.table = Some(bytes);
                self.seed = seed;
                self.fields.clear();
                self.record(request, &format!("published,{hint}"));
            }
        }
    }

    fn edit(&mut self, removed: &[u64], records: &[Rela], capacity: usize) {
        let args = std::iter::once(capacity as u64).chain(removed.iter().copied());
        let payload = records.iter().flat_map(|r| [r.offset, u64::from(r.kind), u64::from(r.sym), r.addend as u64]);
        let request = format!("patch|{}|{}", csv(args), csv(payload));
        self.watched.extend(removed);
        self.watched.extend(records.iter().map(|r| r.offset));
        let Some(bytes) = &self.table else {
            let result = match absent(records) {
                Ok(()) => "unchanged",
                Err(error) => {
                    assert_eq!(error, "a relative relocation needs the packed table the full link had no use for");
                    "missingTable"
                }
            };
            self.record(request, result);
            return;
        };
        match patch(bytes, |p| removed.contains(&p), records, capacity) {
            Ok((data, fields)) => {
                let size = data.len();
                self.table = Some(data);
                for (p, value) in fields {
                    self.fields.insert(p, value);
                }
                self.record(request, &format!("published,{size}"));
            }
            Err(error) => self.record(
                request,
                match error.as_str() {
                    "the packed relocations are malformed" => "unreadable",
                    "a packed relocation is outside the file" => "unmapped",
                    "the packed relocations' room is full" => "tooLarge",
                    _ => panic!("unexpected rewrite failure: {error}"),
                },
            ),
        }
    }

    fn layouts(&mut self) {
        let w = self.arch.word_size();
        let last = (u64::MAX >> (64 - 8 * w)) - 1;
        let edge = BASE + (w * 8 - 1) * w;
        self.layout(&[BASE, BASE + w], 0, true, 5);
        self.layout(&[edge, BASE + 2 * w, BASE, edge + w, edge, BASE], 6, true, u64::MAX);
        self.layout(&[last], 8, false, 17);
        self.layout(&[last, last - w, last - w], 4, true, 3);
        self.layout(&[], 0, true, 9);
        self.layout(&[], 2, true, 25);
        self.layout(&[BASE + 2, BASE + 2 + w, BASE + 7 * w], 3, true, 8);
        self.layout(&[BASE + w, edge + w, BASE, BASE + w], 5, true, 0);
    }

    fn edits(&mut self) {
        fn packed(offset: u64, addend: i64) -> Rela {
            Rela { offset, addend, kind: R_X86_64_RELATIVE, sym: 0 }
        }

        let residual = [Rela { sym: 3, ..packed(BASE, 1) }, Rela { kind: 1, ..packed(BASE, 2) }, packed(BASE + 1, 3)];
        let moved = BASE + 1024;
        self.edit(&[BASE + 512], &[packed(moved, 2), packed(moved, -1)], 64);
        self.edit(&[BASE], &[packed(BASE, 9), packed(0x8000, 8)], 64);
        self.edit(&[moved], &[packed(BASE, 7)], 8);
        self.edit(&[], &residual, 64);
        self.edit(&[BASE, BASE + 8, moved], &[], 8);
        self.edit(&[], &[packed(BASE, i64::MIN)], 8);

        // The loader can read both of these. The checked patch reader
        // rejects a cursor overflow and a bitmap without a preceding base.
        self.layout(&[u64::MAX - 1], 1, true, 9);
        self.edit(&[], &[], 64);
        self.layout(&[], 1, true, 0);
        self.edit(&[], &[], 64);

        self.seed = 1;
        self.fields.clear();
        self.table = None;
        self.record("absent|1|".into(), "published,0");
        self.edit(&[], &[packed(BASE, 8)], 64);
        self.edit(&[], &residual, 64);
        self.layout(&[BASE], 2, true, 10);

        // Run every ordered pair from this menu, starting each pair from
        // a fresh padded table. In particular, the second edit can observe
        // an empty table, changed addends, or a failed first transaction.
        let steps: [fn(&mut Self); 6] = [
            |s| s.layout(&[BASE + 24], 0, true, 30),
            |s| s.layout(&[BASE + 512, BASE], 2, true, 40),
            |s| s.edit(&[BASE], &[packed(BASE + 8, -4), packed(BASE + 8, 5)], 32),
            |s| s.edit(&[BASE, BASE + 8, BASE + 512], &[], 8),
            |s| s.edit(&[], &[packed(BASE + 24, 6), packed(BASE + 32, 7)], 8),
            |s| s.edit(&[], &[packed(BASE + 8, 8), packed(0x8000, 9)], 32),
        ];
        for first in steps {
            for second in steps {
                self.layout(&[BASE, BASE + 8], 4, true, 100);
                first(self);
                second(self);
            }
        }

        // Each new rewrite parses the most recently committed bytes.
        for i in 0..20 {
            let site = BASE + i * 264;
            let previous = site.saturating_sub(264);
            let last = if i % 5 == 1 { 0x8000 } else { site };
            let room = if i % 5 == 3 { 8 } else { 256 };
            self.edit(&[previous], &[packed(site, i as i64), packed(site + 8, -1), packed(last, -7)], room);
        }
    }
}

#[test]
#[ignore = "consumed by scripts/check-relr-proof.sh"]
fn emit_relr_trace() {
    let mut output = String::new();
    for arch in [Arch::X86, Arch::X86_64] {
        for big in [false, true] {
            let mut trace = Trace {
                output: &mut output,
                arch,
                big,
                table: None,
                seed: 0,
                fields: BTreeMap::new(),
                watched: BTreeSet::from([0]),
            };
            trace.layouts();
            if arch == Arch::X86_64 && !big {
                trace.edits();
            }
        }
    }
    std::fs::write(std::env::var_os("RELR_TRACE").expect("missing trace path"), output).unwrap();
}
