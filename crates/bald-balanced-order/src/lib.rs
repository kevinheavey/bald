pub mod placement;

use anyhow::Result;
use bald_balanced_order_types::BalancedOrder;
use bald_balanced_partition::sections::Sections;
use bald_elf_types::{SHF_EXECINSTR, STT_SECTION};
use bald_input_types::{FileRef, InputSectionId, InputSymbolId};
use bald_layout_merge_types::OutputSection;
use bald_layout_placement::Placement;
use bald_par::Par;
use bald_resolve_types::{Definition, Resolution};

pub struct Input<'a, 'link> {
    pub files: &'a [FileRef<'link>],
    pub resolution: &'a Resolution<'link>,
    pub placements: &'a [&'link mut [Placement]],
    pub outsecs: &'a [OutputSection],
    pub options: &'a BalancedOrder,
    pub diagnostics: &'a bald_args_diagnostics::Diagnostics,
}

pub fn order(par: &Par, input: Input<'_, '_>) -> Result<Vec<InputSectionId>> {
    let mut sections = Sections::default();
    for (fi, file) in input.files.iter().enumerate() {
        for (si, symbol) in file.symbols.iter().enumerate() {
            if symbol.sym_type() == STT_SECTION || file.sym_name(symbol).is_empty() {
                continue;
            }
            if si >= file.first_global {
                let global = input.resolution.file_globals[fi][si - file.first_global];
                let this = InputSymbolId::from_usize_unchecked(fi, si);
                if !matches!(input.resolution.globals[global.index()].def,
                    Definition::Section(origin) if origin == this)
                {
                    continue;
                }
            }
            let Some(section) = file.sym_real_section(si) else {
                continue;
            };
            let id = InputSectionId::from_usize_unchecked(fi, section.index());
            let header = &file.sections[section.index()];
            let Some(out) = input.placements[fi][section.index()].out_sec.output_section() else {
                continue;
            };
            if !placement::movable(file, section.index(), &input.outsecs[out]) {
                continue;
            }
            // Match the input name before scripts or built-in rules combine
            // sections such as .text.hot and .text.cold into one output.
            let group = input.options.group(file.section_name(header));
            sections.add(id, header.sh_flags & SHF_EXECINSTR != 0, header.sh_size, group);
            if input.options.startup {
                sections.name(id, file.sym_name(symbol));
            }
        }
    }
    sections.order(
        par,
        input.options,
        |id| input.files[id.file().index()].section_bytes(id.section().index()),
        || input.diagnostics.warn(format_args!("temporal profile matches no live functions")),
    )
}
