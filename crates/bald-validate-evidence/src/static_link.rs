//! Invocation facts which must stay fixed while a static executable moves.
//! Resolve operands, archives, and symbol requests afresh at every stage.
use bald_validate_build_id::BuildId;
use bald_validate_invocation::{Driver, Icf, Invocation};
use std::path::PathBuf;

#[derive(PartialEq, Eq)]
pub struct StaticProfile {
    output: PathBuf,
    driver: Driver,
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
            && !cmd.stripped
            && !cmd.emit_relocs
            && !cmd.relocatable
            && !cmd.shared
            && !cmd.pie
            // musl-gcc also passes -dynamic-linker for static CRT links.
            && (cmd.interpreter.is_none() || cmd.incremental_crt())
            && cmd.gcc_plugin.is_none()
            && cmd.inputs.iter().all(|input| input.state.static_only)
            && !cmd.uses_dsos()
    }

    pub fn new(cmd: &Invocation) -> Option<Self> {
        Self::eligible(cmd).then(|| Self {
            output: cmd.output.clone(),
            driver: cmd.driver,
            interpreter: cmd.interpreter.clone(),
            gc: cmd.gc_sections,
            icf: cmd.icf,
            unique: cmd.keep_unique.clone(),
            stack: cmd.execstack,
            build_id: cmd.build_id,
        })
    }
}
