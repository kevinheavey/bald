#![forbid(unsafe_code)]
use anyhow::Result;
use bald_archive_providers::IdMemberOrder;
use bald_wasm_archive::archive::Lazy;
use bald_wasm_inputs::inputs::{ArchivePool, PARSE_MIN_BYTES};
use bald_wasm_names::names::Names;
pub struct Providers<'a, 'rows> {
    pub names: Names<'a>,
    pub members: Vec<&'rows [usize]>,
    pub order: IdMemberOrder,
}

fn rows(mut ids: &[usize], lengths: Vec<usize>) -> Vec<&[usize]> {
    let rows = lengths
        .into_iter()
        .map(|len| {
            let (member, rest) = ids.split_at(len);
            ids = rest;
            member
        })
        .collect();
    assert!(ids.is_empty(), "archive provider rows must cover every emitted ID");
    rows
}

pub fn intern<'a, 'rows>(
    par: &bald_par::Par,
    lazy: &[Lazy<'a>],
    archive_pool: Option<&ArchivePool>,
    ids: &'rows mut Vec<usize>,
) -> Result<Providers<'a, 'rows>> {
    let mut names = Names::default();
    // Native provider metadata estimates capacity, excluding bitcode. Avoid
    // growing and copying both interner arrays repeatedly on large archives.
    let provider_names: usize = lazy.iter().map(|member| member.definitions.len()).sum();
    let parallel_names = archive_pool.map(|pool| &**pool).filter(|pool| {
        pool.current_num_threads() > 1
            && provider_names >= 4 * 1024
            // Medium tables repay parallel hashing only when spellings carry
            // enough bytes. Many short archive names keep the serial path.
            && (provider_names >= 32 * 1024
                || lazy.iter().flat_map(|member| &member.definitions)
                    .map(|name| name.len()).sum::<usize>() >= PARSE_MIN_BYTES)
            && lazy.iter().all(|member| member.bitcode_metadata.is_none())
    });
    let mut member_lengths = Vec::with_capacity(lazy.len());
    *ids = if let Some(pool) = parallel_names {
        let inputs = lazy.iter().flat_map(|member| member.definitions.iter().copied());
        let (built, ids) = Names::parallel_inputs(par, inputs, provider_names, pool);
        names = built;
        member_lengths.extend(lazy.iter().map(|member| member.definitions.len()));
        ids
    } else {
        if provider_names >= 4 * 1024 {
            names.reserve(provider_names);
        }
        let mut ids = Vec::with_capacity(provider_names);
        for member in lazy {
            let start = ids.len();
            if member.bitcode_metadata.is_none() {
                ids.extend(member.definitions.iter().map(|&name| names.intern_input(name)));
            } else {
                ids.extend(member.definitions().map(|name| names.intern(name)));
            }
            member_lengths.push(ids.len() - start);
        }
        ids
    };
    let members = rows(ids, member_lengths);
    let order = if provider_names == names.symbol_count() && lazy.iter().all(|member| member.bitcode_metadata.is_none())
    {
        IdMemberOrder::new_unique(names.symbol_count(), &members)
    } else {
        IdMemberOrder::new(names.symbol_count(), &members)
    }?;
    Ok(Providers { names, members, order })
}

#[test]
fn provider_rows_include_empty_members_and_repeated_names() {
    for count in [0, 4095, 4096, 32767, 32768] {
        let mut ids = vec![0; count];
        ids.extend([1, 1]);
        let members = rows(&ids, vec![count, 0, 2]);
        assert_eq!(members, [&ids[..count], &[], &[1, 1]]);
    }
}
