//! The names that archive members offer.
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

/// Give the names that a native member defines their numbers, after `ids`.
#[inline]
fn number<'a>(names: &mut Names<'a>, definitions: &[&'a str], ids: &mut Vec<usize>) {
    for name in definitions {
        ids.push(names.intern_input(name));
    }
}

/// The same for a bitcode member.
fn number_bitcode<'a>(names: &mut Names<'a>, member: &Lazy<'a>, ids: &mut Vec<usize>) {
    ids.extend(member.definitions().map(|name| names.intern(name)));
}

/// Number the names of all members in their order. How many each has.
fn number_all<'a>(names: &mut Names<'a>, lazy: &[Lazy<'a>], ids: &mut Vec<usize>) -> Vec<usize> {
    let mut lengths = Vec::with_capacity(lazy.len());
    for member in lazy {
        let start = ids.len();
        if member.is_native() {
            number(names, member.native_definitions(), ids);
        } else {
            number_bitcode(names, member, ids);
        }
        lengths.push(ids.len() - start);
    }
    lengths
}

/// Cut the numbers of all members into those of each.
fn rows<'rows>(ids: &'rows [usize], lengths: &[usize]) -> Vec<&'rows [usize]> {
    let mut rows = Vec::with_capacity(lengths.len());
    let mut start = 0;
    for &length in lengths {
        let end = start + length;
        rows.push(&ids[start..end]);
        start = end;
    }
    assert!(start == ids.len(), "archive provider rows must cover every emitted ID");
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
    let provider_names: usize = lazy.iter().map(|member| member.native_definitions().len()).sum();
    let parallel_names = archive_pool.map(|pool| &**pool).filter(|pool| {
        pool.current_num_threads() > 1
            && provider_names >= 4 * 1024
            // Medium tables repay parallel hashing only when spellings carry
            // enough bytes. Many short archive names keep the serial path.
            && (provider_names >= 32 * 1024
                || lazy.iter().flat_map(|member| member.native_definitions())
                    .map(|name| name.len()).sum::<usize>() >= PARSE_MIN_BYTES)
            && lazy.iter().all(|member| member.is_native())
    });
    let member_lengths;
    *ids = if let Some(pool) = parallel_names {
        let inputs = lazy.iter().flat_map(|member| member.native_definitions().iter().copied());
        let (built, ids) = Names::parallel_inputs(par, inputs, provider_names, pool);
        names = built;
        member_lengths = lazy.iter().map(|member| member.native_definitions().len()).collect();
        ids
    } else {
        if provider_names >= 4 * 1024 {
            names.reserve(provider_names);
        }
        let mut ids = Vec::with_capacity(provider_names);
        member_lengths = number_all(&mut names, lazy, &mut ids);
        ids
    };
    let members = rows(ids, &member_lengths);
    let order = if provider_names == names.symbol_count() && lazy.iter().all(|member| member.is_native()) {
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
        let members = rows(&ids, &[count, 0, 2]);
        assert_eq!(members, [&ids[..count], &[], &[1, 1]]);
    }
}
