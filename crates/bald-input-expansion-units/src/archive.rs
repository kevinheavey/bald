use crate::pending::Disposition;
use crate::{eager_unit_at, lazy_indexed_unit_at, lazy_scanned_unit_at, pending};
use anyhow::Result;
use bald_error::implementation::integer_context as int_context;
use bald_input_archive as archive;
use bald_input_cache_state as cache;
use bald_input_expansion_group::RawGroup;
use bald_input_load::InputContext;
use bald_input_scan::is_bitcode;
use bald_input_types::{LazyRows, MemberUnit, RawInput};
use bald_par::ParIteratorExt;
use rayon::prelude::*;
use std::path::Path;

#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn expand<'link>(
    par: &bald_par::Par,
    input_context: &InputContext<'link>,
    path: &'link str,
    data: &'link [u8],
    thin: bool,
    (whole_archive, _as_needed, copy_needed, static_mode): (bool, bool, bool, bool),
    (rank, grouped): (u32, bool),
    (source_path, position): (&Path, usize),
) -> Result<RawGroup<'link>> {
    let storage = input_context.storage();
    let archive::ExpandedArchive { members, member_bytes, member_spans, index } = {
        archive::parse_archive_at_path_with_stats(
            par,
            input_context,
            path,
            source_path,
            data,
            thin,
            position,
            !input_context.lld() && !whole_archive,
        )
    }?;
    check_counts(members.len(), member_spans.len())?;
    if let Some(reports) = input_context.archive_reports() {
        // lld counts the members it can load: relocatable ELF and bitcode.
        let loadable = |member: &&archive::Member<'_>| {
            is_bitcode(member.data)
                || member.data.starts_with(b"\x7fELF")
                    && member.data.get(16..18).is_some_and(|kind| {
                        if member.data[5] == bald_elf_types::ELFDATA2MSB { kind == [0, 1] } else { kind == [1, 0] }
                    })
                || thin && bald_input_storage::is_missing_thin_member(member.data)
        };
        reports.record(path, position, members.iter().filter(loadable).map(|member| member.name));
    }
    let min_len = bald_performance_policy::extraction::PRODUCTION.archive_expansion_min_len(
        thin,
        members.len(),
        data.len(),
        rayon::current_num_threads,
    );
    let archive_name_len = u32::try_from(path.len()).map_err(|e| int_context(e, "archive path length overflow"))?;
    let rlib = path.ends_with(".rlib");
    let construct = |par: &bald_par::Par,
                     member: archive::Member<'link>,
                     offset: usize,
                     disposition: Disposition<'link>,
                     names: Option<&bald_input_archive_index::Index<'link>>| {
        let indexed = names.map(|index| (index, offset));
        let scan = match disposition {
            Disposition::Scanned(scan) => Some(scan),
            Disposition::Unscanned => None,
            Disposition::Excluded => {
                return Ok(RawInput::Member(storage.with_arena(|arena| unsafe {
                    arena.boxed_borrowed(MemberUnit {
                        grouped: grouped.into(),
                        has_deplibs: false,
                        name: member.name,
                        archive_name_len,
                        rank,
                        read_until: rank.into(),
                        data: member.data,
                        syms: LazyRows::EMPTY,
                        meta: &[],
                    })
                })));
            }
        };
        let nonrel = member.data.starts_with(b"\x7fELF")
            && member.data.get(16..18).is_some_and(|kind| {
                if member.data[5] == bald_elf_types::ELFDATA2MSB { kind != [0, 1] } else { kind != [1, 0] }
            });
        if nonrel {
            anyhow::ensure!(
                !input_context.lld() || !whole_archive,
                "{}: not a relocatable object file in --whole-archive",
                member.name
            );
            if !input_context.lld() && matches!(crate::kind::detect_kind(member.data), crate::kind::Kind::SharedObject)
            {
                let fallback = archive::lto::parts(member.name, path.len())
                    .map(|(_, name, _)| name)
                    .or_else(|| member.name.strip_prefix(path)?.strip_prefix('(')?.strip_suffix(')'))
                    .unwrap_or(member.name);
                let data = storage.with_arena(|arena| arena.aligned_copy(member.data));
                let mut dso = bald_input_shared::shared_object(
                    par,
                    input_context,
                    (member.name, None),
                    Some(fallback.as_bytes()),
                    (!whole_archive, copy_needed),
                    data,
                    false,
                    (rank, true),
                )?;
                dso.archive_mode = Some(static_mode);
                return Ok(RawInput::Dso(dso));
            }
        }
        let foreign = nonrel || (!member.data.starts_with(b"\x7fELF") && !is_bitcode(member.data));
        let missing = names.filter(|_| thin && bald_input_storage::is_missing_thin_member(member.data));
        if foreign && missing.is_none() && input_context.lld() && !(rlib && member.name.ends_with("(lib.rmeta)")) {
            let inner = member.name.get(path.len() + 1..member.name.len() - 1).unwrap_or(member.name);
            input_context.warn(format_args!("{path}: archive member '{inner}' is neither ET_REL nor LLVM bitcode"));
        }
        if whole_archive && !nonrel {
            let recorder = cache::CacheRecorder::disabled();
            return eager_unit_at(
                par,
                storage,
                recorder,
                member.name,
                member.data,
                None,
                (archive_name_len, rank),
                Some(offset),
            );
        }
        if let Some(index) = missing {
            let names = index.names(par, offset);
            let (syms, meta) = bald_input_scan::retain_summary(
                storage,
                storage.name_hash().keys(),
                names.len(),
                names.iter().copied().map(bald_input_types::LazySym::StrongDef),
            );
            return Ok(RawInput::Member(storage.with_arena(|arena| unsafe {
                arena.boxed_borrowed(MemberUnit {
                    grouped: grouped.into(),
                    has_deplibs: false,
                    name: member.name,
                    archive_name_len,
                    rank,
                    read_until: rank.into(),
                    data: member.data,
                    syms: LazyRows::Ready(syms),
                    meta,
                })
            })));
        }
        if foreign || (rlib && member.name.ends_with("(lib.rmeta)")) {
            return Ok(RawInput::Member(storage.with_arena(|arena| unsafe {
                arena.boxed_borrowed(MemberUnit {
                    grouped: grouped.into(),
                    has_deplibs: false,
                    name: member.name,
                    archive_name_len,
                    rank,
                    read_until: rank.into(),
                    data: member.data,
                    syms: LazyRows::EMPTY,
                    meta: &[],
                })
            })));
        }
        let unit = if let Some(scan) = scan {
            lazy_scanned_unit_at(
                par,
                storage,
                member.name,
                member.data,
                (archive_name_len, rank),
                Some(offset),
                (indexed, scan),
            )
        } else {
            lazy_indexed_unit_at(
                par,
                storage,
                member.name,
                member.data,
                (archive_name_len, rank),
                Some(offset),
                indexed,
            )?
        };
        if grouped {
            match &unit {
                RawInput::Member(unit) => unit.grouped.store(true, std::sync::atomic::Ordering::Relaxed),
                RawInput::Lto(unit) => unit.grouped.store(true, std::sync::atomic::Ordering::Relaxed),
                RawInput::Object(_) | RawInput::Dso(_) => {}
            }
        }
        Ok(unit)
    };
    let units = if let Some(index) = &index {
        pending::prepare(par, storage, members, member_spans, (path, index), rlib, min_len)?
            .expand(par, min_len, construct)?
    } else {
        par.into_iter(members)
            .zip(par.into_iter(member_spans))
            .with_min_len(min_len)
            .map_par(|par, (member, (offset, _))| construct(par, member, offset, Disposition::Unscanned, None))
            .collect::<Result<_>>()?
    };
    Ok(RawGroup::Many(units, member_bytes))
}

fn check_counts(members: usize, spans: usize) -> Result<()> {
    anyhow::ensure!(members == spans, "archive member and span counts differ");
    Ok(())
}

#[cfg(test)]
#[test]
fn parallel_expansion_never_truncates_unpaired_members_or_spans() {
    assert!(check_counts(0, 0).is_ok());
    assert!(check_counts(2, 2).is_ok());
    assert!(check_counts(2, 1).is_err());
    assert!(check_counts(1, 2).is_err());
}
