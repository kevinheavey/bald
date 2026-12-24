//! The `-z` words that only ask something of the program loader.
use bald_args_elf::ZFlags;
use bald_args_spelling::numbers::{gnu_unsigned, llvm_unsigned};
use bald_args_state::ZOptions;
use bald_elf_types::{
    DF_1_GLOBAL, DF_1_INITFIRST, DF_1_INTERPOSE, DF_1_LOADFLTR, DF_1_NODEFLIB, DF_1_NODELETE, DF_1_NODUMP, DF_1_NOOPEN,
    DF_1_ORIGIN, DF_ORIGIN,
};

/// The value of a `-z` word is not a number that its option accepts.
pub struct BadValue;

/// Record a loader request. The result says whether the word is one.
pub fn request(kw: &str, z: &mut ZOptions, lld: bool) -> Result<bool, BadValue> {
    if flag(kw, &mut z.flags) {
        return Ok(true);
    }
    let Some(size) = kw.strip_prefix("stack-size=") else { return Ok(false) };
    z.flags.stack_size = Some(stack_size(size, lld).ok_or(BadValue)?);
    Ok(true)
}

/// Record a request that has no value.
pub fn flag(kw: &str, flags: &mut ZFlags) -> bool {
    match kw {
        // Executable only when an input's .note.GNU-stack asks — bald's
        // default decision — but asked for, so not worth a warning. As in
        // mold, it outlasts a later `-z noexecstack` and yields to
        // `-z execstack`.
        "execstack-if-needed" => flags.execstack_if_needed = true,
        // lld's: no PT_GNU_STACK header at all; the loader's default
        // stack (executable on some old kernels) applies. A later
        // `-z execstack` or `-z noexecstack` undoes it, as in ld.lld.
        "nognustack" => flags.nognustack = true,
        "global" => flags.dt_flags_1 |= DF_1_GLOBAL,
        // DF_1_GLOBAUDIT: DT_AUDIT applies to every object the process loads.
        "globalaudit" => flags.dt_flags_1 |= 0x0100_0000,
        // DF_GNU_1_UNIQUE: the loader loads this object at most once.
        "unique" => flags.gnu_flags_1 |= 1,
        "nounique" => flags.gnu_flags_1 &= !1,
        "initfirst" => flags.dt_flags_1 |= DF_1_INITFIRST,
        "interpose" => flags.dt_flags_1 |= DF_1_INTERPOSE,
        "loadfltr" => flags.dt_flags_1 |= DF_1_LOADFLTR,
        "nodefaultlib" => flags.dt_flags_1 |= DF_1_NODEFLIB,
        "nodelete" => flags.dt_flags_1 |= DF_1_NODELETE,
        "nodlopen" => flags.dt_flags_1 |= DF_1_NOOPEN,
        "nodump" => flags.dt_flags_1 |= DF_1_NODUMP,
        // ld sets the old flag as well: a loader that predates DT_FLAGS_1
        // still has to know it must expand $ORIGIN.
        "origin" => {
            flags.dt_flags_1 |= DF_1_ORIGIN;
            flags.dt_flags |= DF_ORIGIN;
        }
        _ => return false,
    }
    true
}

/// GNU ld reads the size as a signed number.
fn stack_size(text: &str, lld: bool) -> Option<u64> {
    if lld { llvm_unsigned(text, 0) } else { gnu_unsigned(text).filter(|&size| size <= i64::MAX as u64) }
}

/// Whether the stack is executable, or `None` to let the inputs decide.
pub fn stack_permission(z: &ZOptions) -> Option<bool> {
    if z.flags.execstack_if_needed && z.execstack == Some(false) { None } else { z.execstack }
}
