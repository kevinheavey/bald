//! Invocation facts which must stay fixed while a static executable moves.
//! Resolve operands, archives, and symbol requests afresh at every stage.
use bald_validate_build_id::BuildId;
use bald_validate_invocation::{Driver, GccPlugin, Icf, Invocation};
use std::path::PathBuf;

#[derive(PartialEq, Eq)]
pub struct StaticProfile {
    output: PathBuf,
    driver: Driver,
    plugin: Option<GccPlugin>,
    stripped: bool,
    relax: bool,
    interpreter: Option<String>,
    gc: bool,
    icf: Option<Icf>,
    unique: Vec<String>,
    stack: Option<bool>,
    build_id: BuildId,
}

impl StaticProfile {
    pub fn eligible(cmd: &Invocation) -> bool {
        cmd.incremental
            && !cmd.no_incremental
            && cmd.eh_frame_hdr
            && !cmd.emit_relocs
            && !cmd.relocatable
            && !cmd.shared
            && !cmd.pie
            && (Self::standalone(cmd) || cmd.incremental_crt())
            && cmd.inputs.iter().all(|input| input.state.static_only)
            && !cmd.uses_dsos()
    }

    // The musl driver passes -dynamic-linker even with -static.
    pub fn standalone(cmd: &Invocation) -> bool {
        cmd.interpreter.is_none() && cmd.gcc_plugin.is_none() && !cmd.stripped
    }

    pub fn new(cmd: &Invocation) -> Option<Self> {
        Self::eligible(cmd).then(|| Self {
            output: cmd.output.clone(),
            driver: cmd.driver,
            plugin: cmd.gcc_plugin.clone(),
            stripped: cmd.stripped,
            relax: cmd.unchecked.iter().map(String::as_str).rfind(|s| matches!(*s, "--relax" | "--no-relax"))
                != Some("--no-relax"),
            interpreter: cmd.interpreter.clone(),
            gc: cmd.gc_sections,
            icf: cmd.icf,
            unique: cmd.keep_unique.clone(),
            stack: cmd.execstack,
            build_id: cmd.build_id,
        })
    }
}

/// A SIZE field names a particular input definition, independent of its placement.
pub fn size(
    objects: &[bald_validate_elf::Elf<'_>],
    bindings: &bald_validate_bindings::Bindings<'_>,
    target: Option<(usize, usize)>,
    reference: bald_validate_elf::Symbol<'_>,
    dynamic: bool,
) -> Result<u64, String> {
    let Some((owner, row)) = target else {
        if !dynamic && (reference.section, reference.bind, reference.value, reference.size) == (0, 2, 0, 0) {
            return Ok(0);
        }
        return Err("SIZE without an input definition".into());
    };
    let winner = objects[owner].symbols[row];
    if !matches!(winner.kind, 0..=2 | 6) && (dynamic || winner.kind != 10) {
        return Err("unsupported SIZE definition".into());
    }
    Ok(bindings.definition_size(winner))
}
