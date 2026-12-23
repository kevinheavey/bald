//! The checks a PE link makes of its inputs and options before planning
//! the image: ID capacities, machines, alignments and 32-bit field widths.
use anyhow::{Context, Result, bail};
use bald_coff::CoffObject;
use bald_coff_archive::ShortImport;
use bald_coff_types::{IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64};
use bald_error::implementation::integer_context as int_context;

#[derive(Clone, Copy)]
pub struct ValidationOptions {
    pub machine: u16,
    pub file_alignment: u32,
    pub section_alignment: u32,
    pub stack_reserve: u64,
    pub stack_commit: u64,
    pub heap_reserve: u64,
    pub heap_commit: u64,
}

/// The first stack or heap size that a PE32 header has no room for.
fn too_wide(opts: &ValidationOptions) -> Option<(&'static str, u64)> {
    if opts.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386 {
        for (name, value) in [
            ("/STACK reserve", opts.stack_reserve),
            ("/STACK commit", opts.stack_commit),
            ("/HEAP reserve", opts.heap_reserve),
            ("/HEAP commit", opts.heap_commit),
        ] {
            if value > u64::from(u32::MAX) {
                return Some((name, value));
            }
        }
    }
    None
}

pub fn validate_options<'a>(
    objects: &'a [CoffObject<'a>],
    imports: &[ShortImport],
    opts: ValidationOptions,
) -> Result<(u64, u64, bool, u64)> {
    let total_sections = objects.iter().try_fold(0usize, |total, object| {
        u32::try_from(object.sections.len()).map_err(|e| int_context(e, "PE object section count exceeds u32"))?;
        total.checked_add(object.sections.len()).context("aggregate PE section count overflows usize")
    })?;
    validate_id_capacities(objects.len(), total_sections)?;
    if !matches!(
        opts.machine,
        IMAGE_FILE_MACHINE_AMD64
            | IMAGE_FILE_MACHINE_ARM64
            | bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC
            | bald_coff_types::IMAGE_FILE_MACHINE_I386
    ) {
        return Err(bald_error::unsupported(format!("unsupported PE machine {:#06x}", opts.machine)));
    }
    if let Some((name, value)) = too_wide(&opts) {
        return Err(bald_error::invalid_invocation(format!("{name} {value:#x} does not fit a 32-bit image")));
    }
    for object in objects {
        if !bald_coff_types::compatible_machine(opts.machine, object.header.machine) {
            bail!(
                "{}: COFF machine {:#06x} does not match output machine {:#06x}",
                object.name,
                object.header.machine,
                opts.machine
            );
        }
    }
    for import in imports {
        if !bald_coff_types::compatible_machine(opts.machine, import.machine) {
            bail!(
                "import `{}` from {} has COFF machine {:#06x}, but the output machine is {:#06x}",
                import.name,
                import.dll,
                import.machine,
                opts.machine
            );
        }
    }
    let file_align = opts.file_alignment as u64;
    let sect_align = opts.section_alignment as u64;
    // Both frontends serialize these independent powers of two, even when
    // the resulting image requires a specialized loader.
    if !opts.file_alignment.is_power_of_two() {
        bail!("PE file alignment must be a power of two");
    }
    if !opts.section_alignment.is_power_of_two() {
        bail!("PE section alignment must be a power of two");
    }
    // A commit above its reserve is written as given, as lld-link and GNU ld
    // write it: the loader rounds the reserve up to cover the commit.
    let arm64 = opts.machine == IMAGE_FILE_MACHINE_ARM64;
    let thunk_size = if arm64 { 12 } else { 6 };
    Ok((file_align, sect_align, arm64, thunk_size))
}

fn validate_id_capacities(objects: usize, input_sections: usize) -> Result<()> {
    u32::try_from(objects).map_err(|e| int_context(e, "PE object count exceeds u32"))?;
    // Preparation can add at most the ctor/dtor/common sections plus five
    // import/export/debug/thunk sections. Reserve all eight up front so every
    // subsequent ID construction is a branch-free cast.
    let output_section_bound = input_sections.checked_add(8).context("PE output-section bound overflows usize")?;
    u32::try_from(output_section_bound).map_err(|e| int_context(e, "PE output-section count exceeds u32"))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::validate_id_capacities;

    #[test]
    fn compact_id_bounds_are_fallible() {
        validate_id_capacities(10, 20).unwrap();
        let overflow = u32::MAX as usize + 1;
        assert!(validate_id_capacities(overflow, 0).is_err());
        assert!(validate_id_capacities(0, overflow).is_err());
    }
}
