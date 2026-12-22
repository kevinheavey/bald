//! Replay can only install an existing layout or one configured with the same options as a parsed script.
use bald_args_elf::{DynamicArgs, ElfArgs, Magic, SectionOrder};
use bald_args_state::{CommonState, ElfLayoutState, ElfLinkState};
use bald_script_sections::Sections;
use std::sync::Arc;

#[repr(transparent)]
pub(super) struct Configured(Arc<Sections>);

impl Configured {
    // Address overrides depend on SEGMENT_START reads in the finished commands.
    pub(super) fn replay(
        elf: &mut ElfArgs,
        base: Option<u64>,
        edit: impl FnOnce(&mut Sections, &mut DynamicArgs, &SectionOrder),
    ) -> Self {
        let edit_layout = |layout: &mut Sections| {
            layout.lld = elf.linking.ld_lld;
            edit(layout, &mut elf.dynamic, &elf.layout.section_order);
        };
        if let Some(mut existing) = elf.script.script_sections.take() {
            edit_layout(Arc::make_mut(&mut existing));
            return Self(existing);
        }
        let mut layout = bald_args_defsym_order::assignment_layout();
        edit_layout(&mut layout);
        Self::new(layout, elf, base)
    }

    pub(super) fn new(mut layout: Sections, elf: &ElfArgs, base: Option<u64>) -> Self {
        let compact = elf.linking.ld_lld && elf.layout.magic != Magic::Normal;
        apply(
            &mut layout,
            compact,
            elf.linking.z_flags.common_page_size,
            elf.linking.noinhibit_exec,
            elf.layout.relro,
            elf.layout.now,
        );
        layout.dot_addresses = elf.layout.control.dot_addresses;
        super::set_address_overrides(&mut layout, &elf.layout.section_start, base, &elf.layout.control);
        Self(Arc::new(layout))
    }

    pub(super) fn install(self, elf: &mut ElfArgs) {
        elf.script.script_sections = Some(self.0);
    }
}

pub(super) fn apply_parsed(
    sections: &mut Sections,
    link: &ElfLinkState,
    layout: &ElfLayoutState,
    common: &CommonState<'_>,
) {
    let compact = common.mode.lld() && layout.args.magic != Magic::Normal;
    let keep = link.unresolved_diagnostics.retains_output();
    apply(sections, compact, link.z.flags.common_page_size, keep, link.z.relro, link.z.now);
    sections.strip_all = common.args.strip_all;
    sections.dot_addresses = layout.args.control.dot_addresses;
    super::set_address_overrides(sections, &layout.args.section_start, common.args.image_base, &layout.args.control);
}

fn apply(sections: &mut Sections, compact: bool, page: Option<u64>, noinhibit: bool, relro: bool, now: bool) {
    sections.noinhibit_exec = noinhibit;
    if let Some(size) = if compact { Some(1) } else { page } {
        sections.set_common_page_size(size);
    }
    sections.z = bald_script_relro_types::ZRelro::new(relro && !compact, now);
}
