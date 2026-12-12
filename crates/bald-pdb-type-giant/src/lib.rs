#![cfg_attr(kani, feature(allocator_api, vec_push_within_capacity))]

//! Decode the sections of a large embedded type stream from validated boundaries.
use anyhow::{Context, Result};
use bald_codeview_types::{Record, Reference, is_precompiled_end, parse_record, record_iter, u32_at};
use rayon::prelude::*;

pub const MIN_BYTES: usize = 32 * 1024 * 1024;
#[cfg(not(test))]
const RECORDS: usize = 64 * 1024;
#[cfg(test)]
const RECORDS: usize = 4;

type Parsed<'a> = (Box<[Record<'a>]>, Box<[Reference]>);

// Compile the production split, fill and publication path at a scaled
// records-per-chunk bound in the proof.
include!("parse.rs");
#[cfg(kani)]
mod proofs;

#[test]
fn split_records_preserve_reference_offsets_and_fallbacks() {
    let mut stream = 4u32.to_le_bytes().to_vec();
    for value in 0x74..0x7d {
        stream.extend_from_slice(&[10, 0, 2, 16, value, 0, 0, 0, 12, 0, 1, 0]);
    }
    let (records, refs) = bald_test_support_par::par(|par| parse(par, &stream)).unwrap().unwrap();
    for (slot, record) in records.iter().enumerate() {
        assert_eq!(record.refs_start as usize, slot);
        assert_eq!(record.references(&refs)[0].at, 4);
    }
    stream.extend_from_slice(&[6, 0, 0x14, 0, 0, 0, 0, 0]);
    assert!(bald_test_support_par::par(|par| parse(par, &stream)).unwrap().is_none());
    stream.truncate(stream.len() - 1);
    assert!(bald_test_support_par::par(|par| parse(par, &stream)).unwrap().is_none());
}
