//! Replay production Writes::store_in from the requests alone in RelrWrites.lean.
//! Small cases expose every byte, including the unchanged image on a failed
//! checked copy. Large uniform writes use an exact run-length certificate.
#![cfg(not(kani))]

use bald_elf_replace_elf::Writes;
use bald_par::Par;
use std::fmt::Write;

type Request = (usize, usize, u8);
const PIECE: usize = 2 << 20;

fn trace(par: &Par, out: &mut String, size: usize, requests: &[Request], large: bool) {
    let mut file = vec![0xa5; size];
    let mut writes = Writes::default();
    let mut cuts = vec![0, size];
    write!(out, "{size}|").unwrap();
    for (i, &(offset, len, seed)) in requests.iter().enumerate() {
        if i != 0 {
            out.push(';');
        }
        write!(out, "{offset},{len},{seed}").unwrap();
        let bytes = if large {
            cuts.extend([offset, offset + len]);
            vec![seed; len]
        } else {
            (0..len).map(|i| seed.wrapping_add((i * 37) as u8)).collect()
        };
        writes.put(offset as u64, bytes);
    }
    let ok = writes.store_in(par, &mut file).is_ok();
    write!(out, "|{}|", u8::from(ok)).unwrap();
    if large {
        assert!(ok);
        cuts.sort_unstable();
        cuts.dedup();
        for (i, bounds) in cuts.windows(2).enumerate() {
            let run = &file[bounds[0]..bounds[1]];
            // No output differences may be hidden by compression, even
            // where a single write spans several parallel pieces.
            assert!(run.iter().all(|&b| b == run[0]));
            if i != 0 {
                out.push(';');
            }
            write!(out, "{},{}", run.len(), run[0]).unwrap();
        }
    } else {
        for (i, b) in file.iter().enumerate() {
            if i != 0 {
                out.push(',');
            }
            write!(out, "{b}").unwrap();
        }
    }
    out.push('\n');
}

#[test]
#[ignore = "consumed by scripts/check-relr-proof.sh"]
#[expect(clippy::disallowed_methods, reason = "start the production parallel store in a test")]
fn emit_relr_writes() {
    let mut out = String::new();
    Par::enter(|par| {
        // Equal starts, nested intervals, a partial overlap, and a
        // touching but isolated final range, in every insertion order.
        for mut rank in 0..720 {
            let mut batch = [(2, 12, 3), (2, 4, 89), (4, 11, 199), (7, 1, 93), (14, 5, 19), (19, 5, 213)];
            for n in (2..=batch.len()).rev() {
                batch.swap(rank % n, n - 1);
                rank /= n;
            }
            trace(par, &mut out, 24, &batch, false);
        }
        // Include dropped zero lengths, file-end exact fits, and errors.
        // Small schedules use the deterministic serial piece order.
        for a in 0..=8 {
            for b in 0..=8 {
                for m in [0, 1, 4, 8] {
                    for n in [0, 1, 4, 8] {
                        trace(par, &mut out, 8, &[(a, m, 211), (b, n, 113)], false);
                    }
                }
            }
        }
        trace(par, &mut out, 0, &[], false);
        trace(par, &mut out, 0, &[(usize::MAX, 0, 127)], false);
        trace(par, &mut out, 8, &[(0, 4, 1), (3, 6, 2), (6, 1, 3)], false);
        trace(par, &mut out, 8, &[(0, 1, 1), (7, 2, 2), (2, 2, 3)], false);
        // Just under, at and over the 4 MiB parallel dispatch threshold,
        // then several multi-piece writes alongside a serial collision.
        for len in [2 * PIECE - 1, 2 * PIECE, 2 * PIECE + 1, 3 * PIECE + 17] {
            trace(par, &mut out, len + 31, &[(7, len, 23), (1, 5, 11), (3, 3, 7)], true);
        }
        let mixed = [
            (7, PIECE + 3, 145),
            (PIECE + 10, PIECE * 2, 37),
            (PIECE * 3 + 10, PIECE - 1, 219),
            (PIECE * 4 + 27, 23, 18),
            (PIECE * 4 + 20, 32, 51),
            (PIECE * 4 + 21, 2, 222),
        ];
        trace(par, &mut out, PIECE * 4 + 52, &mixed, true);
    });
    std::fs::write(std::env::var_os("RELR_WRITES").expect("missing trace path"), out).unwrap();
}
