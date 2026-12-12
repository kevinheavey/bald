use crate::key;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_incr_cet_state::{Overrides, Record, Target};
use bald_elf_incr_endbr_codec::{Member, decode};
use bald_fast_relink_plan::FastPatchPlan;
use bald_input_cache_patch::{FieldWrite, PatchMode};
use bald_input_cache_state::CacheRead;
use bald_relink_reuse::Session;
use bald_relink_state_map::Tree;
use std::collections::BTreeMap;
pub struct Changes {
    pub old: BTreeMap<u64, Target>,
    pub members: BTreeMap<usize, Vec<Member>>,
}
pub struct Context<'cache, 'view> {
    pub cache: CacheRead<'cache>,
    pub session: &'view Session,
    pub image: &'view [u8],
    pub pad: [u8; 4],
    pub nop: [u8; 4],
    pub threading: bool,
    pub scalar_graph_fixed: bool,
}
// The publication proof supplies checked storage for the matching routes.
type MatchedRoutes<T> = Vec<T>;
include!("transitions/prepare.rs");

fn hidden_call_changed(member: &Member, old: &[u8], new: &[u8]) -> Option<bool> {
    let kind = |row: &[u8]| Le::read::<u32>(row, 8);
    let index = |row: &[u8]| Le::read::<u32>(row, 12);
    let (old_index, new_index) = (index(old)?, index(new)?);
    let (old_call, new_call) =
        (kind(old)? == bald_elf_types::R_X86_64_PLT32, kind(new)? == bald_elf_types::R_X86_64_PLT32);
    if (!old_call && !new_call) || old_call == new_call && old_index == new_index {
        return Some(false);
    }
    let hidden = |index| {
        let at = member.bindings.binary_search_by_key(&index, |binding| binding.index).ok()?;
        Some(member.bindings[at].gnu_hidden)
    };
    Some(old_call && hidden(old_index)? || new_call && hidden(new_index)?)
}

fn pie_image(image: &[u8]) -> Option<bool> {
    if Le::read::<u16>(image, 16)? != bald_elf_types::ET_DYN {
        return Some(false);
    }
    let view = bald_elf64_view::Elf64View::parse(image).ok()?;
    for section in view.sections().filter(|section| section.section_type() == bald_elf_types::SHT_DYNAMIC) {
        let bytes = image.get(section.file_range(image.len())?)?;
        if !bytes.len().is_multiple_of(16) {
            return None;
        }
        for row in bytes.as_chunks::<16>().0 {
            if i64::from_le_bytes(row[..8].try_into().ok()?) == bald_elf_types::DT_FLAGS_1
                && u64::from_le_bytes(row[8..].try_into().ok()?) & bald_elf_types::DF_1_PIE != 0
            {
                return Some(true);
            }
        }
    }
    Some(false)
}

/// The bytes a landing pad in state `target` holds: the pad, or the NOP a
/// rewrite left.
fn landing_bytes(target: Target, pad: [u8; 4], nop: [u8; 4]) -> [u8; 4] {
    if target.rewritten() { nop } else { pad }
}

/// Whether the image no longer holds what a raw landing pad's recorded
/// state `old` says is at `at`; `None` past the image's end.
pub(crate) fn stale(image: &[u8], at: usize, old: Target, pad: [u8; 4], nop: [u8; 4]) -> Option<bool> {
    Some(old.raw && image.get(at..at.checked_add(4)?)? != landing_bytes(old, pad, nop))
}

#[cfg(test)]
mod tests {
    use super::hidden_call_changed;
    use bald_binary_read::endian::{ByteOrder, Le};
    use bald_elf_incr_endbr_codec::{Binding, Member};
    use bald_elf_types::{R_X86_64_PC32, R_X86_64_PLT32};
    #[test]
    fn selected_hidden_calls_require_binding_reclassification_only_on_demand_changes() {
        let member = Member {
            bindings: vec![
                Binding { index: 3, address: 0x1000, gnu_hidden: true },
                Binding { index: 4, address: 0x2000, gnu_hidden: false },
            ],
            name: String::new(),
            heads: Vec::new(),
            references: Vec::new(),
            owner: None,
        };
        let row = |kind: u32, index: u32, addend: i64| {
            let mut bytes = [0; 24];
            Le::put_at::<u32>(&mut bytes, 8, kind);
            Le::put_at::<u32>(&mut bytes, 12, index);
            bytes[16..].copy_from_slice(&addend.to_le_bytes());
            bytes
        };
        for (old, new, expected) in [
            (row(R_X86_64_PC32, 3, -4), row(R_X86_64_PLT32, 3, -4), Some(true)),
            (row(R_X86_64_PLT32, 3, -4), row(R_X86_64_PC32, 3, -4), Some(true)),
            (row(R_X86_64_PLT32, 3, -4), row(R_X86_64_PLT32, 3, 0), Some(false)),
            (row(R_X86_64_PC32, 4, -4), row(R_X86_64_PLT32, 4, -4), Some(false)),
            (row(R_X86_64_PLT32, 3, -4), row(R_X86_64_PLT32, 4, -4), Some(true)),
            (row(R_X86_64_PC32, 9, -4), row(R_X86_64_PLT32, 9, -4), None),
        ] {
            assert_eq!(hidden_call_changed(&member, &old, &new), expected);
        }
    }
}

#[cfg(kani)]
mod proofs;

#[cfg(kani)]
mod publication {
    include!("../tests/kani/publication.rs");
}
