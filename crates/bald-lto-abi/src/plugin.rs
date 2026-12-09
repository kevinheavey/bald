//! GNU plugin-api.h records shared with the synchronous linker host.
use std::ffi::{c_char, c_int, c_void};
#[repr(C)]
pub struct LdPluginInputFile {
    pub name: *const c_char,
    pub fd: c_int,
    pub offset: i64,
    pub filesize: i64,
    pub handle: *mut c_void,
}

#[repr(C)]
pub struct LdPluginSymbol {
    pub name: *mut c_char,
    pub version: *mut c_char,
    // Little-endian layout of the old `int def` field.
    pub def: u8,
    pub symbol_type: u8,
    pub section_kind: u8,
    pub unused: u8,
    pub visibility: c_int,
    pub size: u64,
    pub comdat_key: *mut c_char,
    pub resolution: c_int,
}

#[repr(C)]
pub struct LdPluginTv {
    pub tag: c_int,
    // The union is pointer-sized; c_int values live in the low bytes.
    pub value: usize,
}

pub type ClaimFileHook = unsafe extern "C" fn(*const LdPluginInputFile, *mut c_int) -> c_int;
pub type ClaimFileHookV2 = unsafe extern "C" fn(*const LdPluginInputFile, *mut c_int, c_int) -> c_int;

/// Invoke the newest registered claim hook with GNU's actual-use indication.
///
/// # Safety
/// The hooks and both ABI pointers must remain valid for the synchronous call.
pub unsafe fn invoke_claim(
    legacy: ClaimFileHook,
    v2: Option<ClaimFileHookV2>,
    file: *const LdPluginInputFile,
    claimed: *mut c_int,
    known_used: bool,
) -> c_int {
    // SAFETY: the caller supplies the registered hooks and valid ABI records.
    unsafe { v2.map_or_else(|| legacy(file, claimed), |hook| hook(file, claimed, c_int::from(known_used))) }
}

pub fn ldpv_to_stv(visibility: c_int) -> u8 {
    match visibility {
        1 => 3, // LDPV_PROTECTED -> STV_PROTECTED
        2 => 1, // LDPV_INTERNAL  -> STV_INTERNAL
        3 => 2, // LDPV_HIDDEN    -> STV_HIDDEN
        _ => 0, // LDPV_DEFAULT   -> STV_DEFAULT
    }
}

/// Whether `path` names a compiler's LTO plugin, the only kind Bald drives:
/// GCC's `liblto_plugin` (with any prefix or suffix, as in `cyglto_plugin.dll`
/// or `liblto_plugin.so.0`) or LLVM's `LLVMgold`. Decided from the file name,
/// or for an alias from the name it resolves to, without loading the plugin.
pub fn compiler_plugin(path: &str) -> bool {
    let named = |path: &std::path::Path| {
        path.file_name()
            .and_then(|name| name.to_str())
            .is_some_and(|name| name.contains("lto_plugin") || name.starts_with("LLVMgold"))
    };
    let path = std::path::Path::new(path);
    named(path) || path.canonicalize().is_ok_and(|resolved| named(&resolved))
}

/// Why a link loads no `-plugin`, for [`undriven_plugin_warning`].
#[derive(Clone, Copy)]
pub enum Undriven {
    /// GNU mode loads plugins only for a link with LTO IR inputs.
    NoIr,
    /// ld.lld mode runs Bald's own LTO.
    LdLld,
    /// A GNU-style PE/COFF (MinGW) link runs Bald's own LTO for LLVM IR and
    /// refuses GCC's slim LTO objects.
    Pe,
}

/// The warning for a named plugin that is not a compiler's and that this
/// link does not load, so its hooks do not run.
pub fn undriven_plugin_warning(path: &str, why: Undriven) -> String {
    let why = match why {
        Undriven::LdLld => "ld.lld mode loads no -plugin",
        Undriven::NoIr => "plugins are loaded only to compile LTO IR inputs, and this link has none",
        Undriven::Pe => "PE/COFF links load no -plugin",
    };
    format!(
        "plugin {path} is not loaded and its hooks do not run: {why}; Bald supports only compiler \
         LTO plugins (GCC's liblto_plugin, LLVM's LLVMgold)"
    )
}

#[cfg(test)]
mod tests {
    use super::compiler_plugin;

    #[test]
    fn compiler_plugins_are_recognised_by_name() {
        for path in [
            "/usr/libexec/gcc/x86_64-linux-gnu/14/liblto_plugin.so",
            "liblto_plugin.so.0",
            "/usr/lib/gcc/x86_64-pc-cygwin/13/cyglto_plugin.dll",
            "/usr/lib/llvm-19/lib/LLVMgold.so",
            "LLVMgold.dylib",
        ] {
            assert!(compiler_plugin(path), "{path}");
        }
        for path in ["./plugin.so", "/nonexistent/libdep.so", "gold.so"] {
            assert!(!compiler_plugin(path), "{path}");
        }
    }
}
