//! GNU partial-output identity without extra hashing on ordinary sections.
#![forbid(clippy::pub_use)]
use bald_layout_merge_types::OutputSectionId;
use bald_layout_script_types::OutSecs;
use rustc_hash::FxHashMap;

pub mod classes;

#[derive(Default)]
pub struct Sections {
    variants: FxHashMap<(OutputSectionId, u32, u64), OutputSectionId>,
    repeated: classes::Repeated,
}
impl Sections {
    pub fn section(&mut self, outputs: &mut OutSecs, name: &[u8], flags: u64, kind: u32) -> OutputSectionId {
        let usual = |outputs: &mut OutSecs| outputs.get_default_sec(name, flags, kind);
        let primary = self.repeated.section(outputs, (name, flags, kind), true, usual);
        let first = &outputs.secs[primary];
        // The ordinary name/class lookup already separates allocation and
        // exclusion. Only a private-flag mismatch needs a secondary table.
        let private = 0xfff0_0000;
        if !first.inputs.any() || (first.flags ^ flags) & private == 0 {
            return primary;
        }
        *self.variants.entry((primary, kind, flags & private)).or_insert_with(|| outputs.add_another(name, flags, kind))
    }
}
