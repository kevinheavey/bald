//! Share the member scan of an ordinary archive mentioned more than once.
//!
//! Every occurrence still goes through path resolution, dependency tracking
//! and the loader. Match both the opened byte range and the display name.
//! A different generation or a different diagnostic name gets its own scan.
use anyhow::Result;
use bald_input_expansion_group::RawGroup;
use bald_input_load::InputContext;
use bald_input_types::{MemberUnit, RawInput};
use std::collections::BTreeMap;
use std::path::Path;

#[derive(Clone, Copy)]
pub struct Archive<'link> {
    pub path: &'link str,
    pub data: &'link [u8],
    pub position: usize,
    pub rank: u32,
    pub grouped: bool,
    pub as_needed: bool,
    pub copy_needed: bool,
}

#[derive(Default)]
pub struct Scans<'link> {
    first: BTreeMap<(usize, usize, &'link str), usize>,
    repeats: Vec<(usize, Archive<'link>)>,
}

impl<'link> Scans<'link> {
    // Whichever worker opens the archive first does the scan. Waiting for
    // it inside another parallel job could block a nested member scan.
    pub fn defer(&mut self, archive: Archive<'link>) -> bool {
        let key = (archive.data.as_ptr() as usize, archive.data.len(), archive.path);
        let first = *self.first.entry(key).or_insert(archive.position);
        if first == archive.position {
            return false;
        }
        self.repeats.push((first, archive));
        true
    }

    pub fn finish(
        self,
        par: &bald_par::Par,
        context: &InputContext<'link>,
        static_mode: bool,
        groups: &mut [Result<RawGroup<'link>>],
    ) {
        for (first, archive) in self.repeats {
            let scanned = groups[first].as_ref().ok().and_then(|group| archive.reuse(context, group));
            groups[archive.position] = match scanned {
                Some(group) => Ok(group),
                None => bald_input_expansion_units::archive::expand(
                    par,
                    context,
                    archive.path,
                    archive.data,
                    false,
                    (false, archive.as_needed, archive.copy_needed, static_mode),
                    (archive.rank, archive.grouped),
                    (Path::new(archive.path), archive.position),
                ),
            };
        }
    }
}

impl<'link> Archive<'link> {
    fn reuse(&self, context: &InputContext<'link>, group: &RawGroup<'link>) -> Option<RawGroup<'link>> {
        let RawGroup::Many(units, bytes) = group else { return None };
        // A foreign member can issue a warning on each occurrence. Plugin
        // inputs have their own registration and archive provenance.
        for unit in units {
            let RawInput::Member(member) = unit else { return None };
            bald_input_types::member_target::native(member.data)?;
            if context.storage().has_native_name(member.name) {
                return None;
            }
        }
        // Keep the command's original positions, also on links too small
        // for the later repeated-member pass. Group and rescan state belong
        // to each occurrence. Only the immutable summary is shared.
        let mut replay = Vec::with_capacity(units.len());
        context.storage().with_arena(|arena| {
            for unit in units {
                let RawInput::Member(member) = unit else { unreachable!() };
                // Trace selection uses the name buffer's identity. Give each
                // opening its own buffer even when the spelling is identical.
                let name = std::str::from_utf8(arena.copy_slice(member.name.as_bytes()))
                    .expect("copy of a UTF-8 archive member name");
                replay.push(RawInput::Member(arena.boxed_no_drop(MemberUnit {
                    grouped: self.grouped.into(),
                    has_deplibs: member.has_deplibs,
                    name,
                    archive_name_len: member.archive_name_len,
                    rank: self.rank,
                    read_until: self.rank.into(),
                    data: member.data,
                    symbols: member.symbols,
                })));
            }
        });
        Some(RawGroup::Many(replay, *bytes))
    }
}
