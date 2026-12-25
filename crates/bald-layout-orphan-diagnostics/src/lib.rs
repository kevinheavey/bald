//! Orphan diagnostics include backend-created sections.
#![forbid(unsafe_code)]
use bald_args_elf::OrphanHandling;
use bald_elf_types::{Arch, SHF_ALLOC, SHF_EXECINSTR, SHT_REL, SHT_RELA, SHT_RISCV_ATTRIBUTES};
use bald_error::implementation::message;
use bald_layout_merge_types::OutputSection;
use bald_script_claim::Claim;
use bald_script_sections::{Command, Sections};

#[derive(Clone, Copy)]
pub struct Options {
    pub arch: Arch,
    pub lld: bool,
    pub pic: bool,
    pub handling: OrphanHandling,
    /// `-r`: no backend inputs or `.comment`.
    pub relocatable: bool,
}
fn named(sc: &Sections, name: &[u8]) -> bool {
    sc.commands()
        .iter()
        .enumerate()
        .any(|(ci, cmd)| matches!(cmd, Command::Output(os) if os.name.as_bytes() == name) && !sc.dropped(ci))
        || sc.claim_linker_made(name).is_some()
        || matches!(
            name,
            b".rela.got" | b".rel.got" | b".plt.got" | b".comment" | b".symtab" | b".strtab" | b".shstrtab"
        ) && sc
            .place(
                sc.linker_file(),
                name,
                if name == b".plt.got" {
                    SHF_ALLOC | SHF_EXECINSTR
                } else if name.starts_with(b".rel") {
                    SHF_ALLOC
                } else {
                    0
                },
            )
            .is_some()
}
pub fn report(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    sc: &Sections,
    outsecs: &[OutputSection],
    fed: &[bool],
    opts: Options,
) -> anyhow::Result<()> {
    report_with(diagnostics, sc, outsecs, fed, opts, None)
}
fn report_with(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    sc: &Sections,
    outsecs: &[OutputSection],
    fed: &[bool],
    opts: Options,
    made: Option<&'static [u8]>,
) -> anyhow::Result<()> {
    if matches!(opts.handling, OrphanHandling::Place | OrphanHandling::Discard) {
        return Ok(());
    }
    let mut names: Vec<&[u8]> = outsecs
        .iter()
        .enumerate()
        .filter(|(i, o)| {
            // LLD owns emitted static relocations through their target section.
            // Keep allocated dynamic relocations and relocation-named PROGBITS
            // in the ordinary orphan policy.
            if opts.lld && o.flags & SHF_ALLOC == 0 && matches!(o.sh_type, SHT_REL | SHT_RELA) {
                return false;
            }
            // The inputs' attributes are merged, not fed: `.ARM.attributes` too.
            fed.get(*i).copied().unwrap_or(false)
                || o.size != 0 && (opts.lld || o.flags & SHF_ALLOC != 0 || o.sh_type == SHT_RISCV_ATTRIBUTES)
        })
        .map(|(_, o)| o.name.as_ref())
        .collect();
    names.extend(made);
    if opts.lld {
        // The symbol and section-name tables are never orphans (gold PR 21682).
        if !opts.relocatable {
            names.push(b".comment");
        }
    } else if !opts.relocatable {
        // Empty backend inputs depend on the target and output kind.
        let x86 = opts.arch.is_x86_family();
        let ppc64 = opts.arch.is_ppc64();
        let ppc32 = opts.arch == Arch::Ppc32;
        let pic_only = ppc64
            || ppc32
            || matches!(
                opts.arch,
                Arch::Aarch64
                    | Arch::Aarch64Be
                    | Arch::Riscv32
                    | Arch::Riscv64
                    | Arch::Riscv32Be
                    | Arch::Riscv64Be
                    | Arch::S390x
            );
        // ARM creates GOT inputs only on demand; emitted ones are already
        // present in outsecs, unlike x86's unconditional backend inputs.
        if (!pic_only || opts.pic) && !matches!(opts.arch, Arch::Arm | Arch::ArmBe) {
            names.push(b".got");
            // PowerPC lazy slots live in .plt, never in .got.plt.
            if !ppc64 && !ppc32 {
                names.push(b".got.plt");
            }
            names.push(if opts.arch.uses_rela() { b".rela.got" } else { b".rel.got" });
        }
        if x86 && opts.pic {
            names.push(b".plt.got");
        }
        if !pic_only && (!x86 || !opts.pic) {
            names.extend([b".iplt".as_slice(), b".igot.plt"]);
            names.push(if opts.arch.uses_rela() { b".rela.iplt" } else { b".rel.iplt" });
        } else if ppc64 || ppc32 && opts.pic {
            // PPC64 creates these even for static links, PPC32 only for PIC,
            // but no .igot.plt. s390x creates no empty IPLT inputs.
            names.extend([b".iplt".as_slice(), b".rela.iplt"]);
        }
    }
    names.sort_unstable();
    names.dedup();
    names.retain(|name| !named(sc, name));
    let fatal = opts.handling == OrphanHandling::Error;
    for name in &names {
        let name = String::from_utf8_lossy(name);
        if fatal {
            eprintln!("bald: error: orphan section `{name}' is not named by the script");
        } else {
            diagnostics.warn(format_args!("orphan section `{name}' is not named by the script"));
        }
    }
    if fatal && !names.is_empty() && !(diagnostics.recovering_errors() && !opts.lld) {
        return Err(bald_error::invalid_invocation(format!(
            "{} orphan section(s) the script does not name (--orphan-handling=error)",
            names.len()
        )));
    }
    Ok(())
}

/// The inputs no pattern of the script takes that still land in an output
/// section the script names (`.eh_frame : { *crt*.o(.eh_frame) }` leaves
/// the other objects' `.eh_frame`): GNU ld and lld report each as an orphan,
/// though `report` passes the output by its name.
#[cold]
pub fn report_unmatched_inputs(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    sc: &Sections,
    files: &[bald_input_types::FileRef<'_>],
    placements: &[&mut [bald_layout_placement::Placement]],
    handling: OrphanHandling,
) -> usize {
    if !matches!(handling, OrphanHandling::Warn | OrphanHandling::Error) {
        return 0;
    }
    let mut count = 0;
    for (file, placed) in files.iter().zip(placements) {
        for (index, section) in file.sections.iter().enumerate().skip(1) {
            let name = file.section_name(section);
            if placed.get(index).is_none_or(|p| p.out_sec == bald_layout_placement::DROPPED)
                || !named(sc, name)
                || sc.place(file.name, name, section.sh_flags).is_some()
            {
                continue;
            }
            count += 1;
            let name = String::from_utf8_lossy(name);
            if handling == OrphanHandling::Error {
                eprintln!("bald: error: unplaced orphan section `{name}' from `{}'", file.name);
            } else {
                diagnostics.warn(format_args!(
                    "orphan section `{name}' from `{}' being placed in section `{name}'",
                    file.name
                ));
            }
        }
    }
    count
}

/// The error for `report_unmatched_inputs`'s count, once the outputs the
/// script does not name are reported too.
#[cold]
pub fn unmatched_inputs_error(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    handling: OrphanHandling,
    count: usize,
) -> anyhow::Result<()> {
    if handling == OrphanHandling::Error && count != 0 && !diagnostics.recovering_errors() {
        return Err(message(format!("{count} orphan section(s) no script pattern takes (--orphan-handling=error)")));
    }
    Ok(())
}

/// What a script does with the `.note.GNU-stack` a partial link makes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StackNote {
    /// No pattern or description names it.
    Orphan,
    /// It stays in an output of its own name.
    Own,
    /// A pattern takes it for `/DISCARD/` or for another output, so the
    /// output has no stack note of its own.
    Taken,
}
/// Match the stack note a `-r` link makes against the script's patterns as
/// an input of `file`: LLD makes it in `<internal>` (`None` here), GNU in the
/// first input file.
#[cold]
pub fn stack_note(sc: &Sections, file: Option<&str>) -> StackNote {
    const NOTE: &[u8] = b".note.GNU-stack";
    let place = match file {
        Some(file) => sc.place(file, NOTE, 0),
        None => sc.place(sc.linker_file(), NOTE, 0),
    };
    match place {
        Some(bald_script_sections::Place::Into { name, .. }) if name == NOTE => StackNote::Own,
        Some(_) => StackNote::Taken,
        None if named(sc, NOTE) => StackNote::Own,
        None => StackNote::Orphan,
    }
}

/// `report` for a `-r` link's script: the sections inputs fed are those
/// some placement names. `stack_note` says whether the linker's own
/// `.note.GNU-stack` is an orphan.
pub fn report_relocatable(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    sc: &Sections,
    outsecs: &[OutputSection],
    placements: &[&mut [bald_layout_placement::Placement]],
    (arch, lld, handling, stack_note): (Arch, bool, OrphanHandling, bool),
) -> anyhow::Result<()> {
    if matches!(handling, OrphanHandling::Place | OrphanHandling::Discard) {
        return Ok(());
    }
    let opts = Options { arch, lld, pic: false, handling, relocatable: true };
    let mut fed: Vec<bool> = outsecs.iter().map(|o| o.inputs.merged()).collect();
    for placement in placements.iter().flat_map(|file| file.iter()) {
        if let Some(slot) = placement.out_sec.output_section().and_then(|s| fed.get_mut(s.index())) {
            *slot = true;
        }
    }
    report_with(diagnostics, sc, outsecs, &fed, opts, stack_note.then_some(b".note.GNU-stack".as_slice()))
}

/// GNU's implicit script also owns a fixed vocabulary of input sections.
#[cold]
pub fn default_discard(
    files: &[bald_input_types::FileRef<'_>],
    relocatable: bool,
    discarded: &[Option<Vec<bool>>],
    script: Option<&Sections>,
) -> Vec<Option<Vec<bool>>> {
    files
        .iter()
        .enumerate()
        .map(|(fi, file)| {
            let mut mask = discarded[fi].clone().unwrap_or_else(|| vec![false; file.sections.len()]);
            for (index, section) in file.sections.iter().enumerate().skip(1) {
                if !default_named(file.section_name(section), relocatable, file.e_machine)
                    && script.is_none_or(|script| {
                        script.place(file.name, file.section_name(section), section.sh_flags).is_none()
                    })
                {
                    mask[index] = true;
                }
            }
            Some(mask)
        })
        .collect()
}
#[cold]
///
/// `property_note` is where GNU ld keeps the merged `.note.gnu.property`,
/// when the output has one: the first input's note that has one (the merge
/// drops the others), or with no such input a section it makes in the last
/// input (`None`). Its default script spells the name `.note.gnu-property`,
/// so that one note is an orphan.
pub fn report_default(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    files: &[bald_input_types::FileRef<'_>],
    placements: &[&mut [bald_layout_placement::Placement]],
    (handling, relocatable): (OrphanHandling, bool),
    property_note: Option<(usize, Option<usize>)>,
) -> anyhow::Result<()> {
    if !matches!(handling, OrphanHandling::Warn | OrphanHandling::Error) {
        return Ok(());
    }
    let mut count = 0;
    let mut report = |file: &bald_input_types::FileRef<'_>, name: &[u8]| {
        count += 1;
        let name = String::from_utf8_lossy(name);
        if handling == OrphanHandling::Error {
            eprintln!("bald: error: unplaced orphan section `{name}' from `{}`", file.name);
        } else {
            diagnostics.warn(format_args!("orphan section `{name}' from `{}`", file.name));
        }
    };
    for (fi, (file, placed)) in files.iter().zip(placements).enumerate() {
        for (index, section) in file.sections.iter().enumerate().skip(1) {
            let name = file.section_name(section);
            if property_note == Some((fi, Some(index)))
                || placed[index].out_sec != bald_layout_placement::DROPPED
                    && !default_named(name, relocatable, file.e_machine)
            {
                report(file, name);
            }
        }
        if property_note == Some((fi, None)) {
            report(file, b".note.gnu.property");
        }
    }
    if handling == OrphanHandling::Error && count != 0 && !diagnostics.recovering_errors() {
        return Err(message(format!(
            "{count} orphan section(s) the default script does not name (--orphan-handling=error)"
        )));
    }
    Ok(())
}

/// Independent orphan policies packed into one byte for core options.
#[derive(Clone, Copy)]
pub struct CorePolicy(u8);
impl CorePolicy {
    pub fn new(unique: bool, discard: bool) -> Self {
        Self(u8::from(unique) | (u8::from(discard) << 1))
    }
    pub fn unique(self) -> bool {
        self.0 & 1 != 0
    }
    pub fn discard(self) -> bool {
        self.0 & 2 != 0
    }
}

fn default_named(name: &[u8], relocatable: bool, machine: u16) -> bool {
    if relocatable {
        bald_layout_bin_names::named_by_relocatable_script(name, machine)
    } else {
        bald_layout_bin_names::named_by_default_script(name)
            || bald_layout_default_names::emulation_named(name, machine)
    }
}
