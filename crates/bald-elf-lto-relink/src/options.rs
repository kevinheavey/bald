//! Which LLVMgold options leave a cached output reusable. The command line
//! hash already covers every option; what matters is what an option makes
//! the plugin do besides compiling the bitcode it was given. Options that
//! write side outputs or diagnostics (`save-temps`, `obj-path=`, `emit-*`,
//! remarks, `dwo_dir=`, index-only links, `debug-pass-manager`), read a file
//! this proof does not know about, or are not known at all, decline.

use std::path::{Path, PathBuf};

/// Options that only steer code generation.
const PURE: &[&str] = &[
    "thinlto",
    "O0",
    "O1",
    "O2",
    "O3",
    "disable-verify",
    "whole-program-visibility",
    "basic-block-address-map",
    "basic-block-sections=labels",
    "basic-block-sections=none",
    "basic-block-sections=all",
    "-emulated-tls",
    "-function-sections",
    "-data-sections",
    "-function-sections=1",
    "-data-sections=1",
    "-function-sections=0",
    "-data-sections=0",
];
/// Option prefixes whose value only steers code generation or its threads.
/// The ThinLTO cache changes how long a link takes, never what it writes.
const PURE_PREFIXES: &[&str] = &[
    "mcpu=",
    "mattr=",
    "-mattr=",
    "jobs=",
    "cache-dir=",
    "cache-policy=",
    "lto-partitions=",
    "-debugger-tune=",
    "-float-abi=",
    "-code-model=",
];

// HIP passes these LLVM switches via both -mllvm and -plugin-opt.
// Only the pass settings below are known to have no other inputs or
// outputs. The command hash includes the switches and their values.
fn amdgpu_codegen(option: &str) -> bool {
    let Some(setting) = option.strip_prefix("-amdgpu-").or_else(|| option.strip_prefix("--amdgpu-")) else {
        return false;
    };
    let (name, value) = setting.split_once('=').map_or((setting, None), |(key, value)| (key, Some(value)));
    match name {
        "early-inline-all" | "function-calls" | "internalize-symbols" => {
            matches!(value, None | Some("true" | "false" | "1" | "0"))
        }
        "kernarg-preload-count" => value.is_some_and(|n| n.parse::<u32>().is_ok()),
        _ => false,
    }
}

/// Whether an option makes the backend report on, or write a file for, each
/// module it compiles.
pub fn reports_modules(option: &str) -> bool {
    const REPORTS: &[&str] = &[
        "dwo_dir=",
        "opt-remarks-",
        "debug-pass-manager",
        "stats-file=",
        "-pass-remarks",
        "-print-",
        "-debug-pass",
        "-stats",
        "-time-passes",
    ];
    let option = if option.starts_with("--") { &option[1..] } else { option };
    REPORTS.iter().any(|report| option.starts_with(report))
}

/// Where in the ThinLTO cache `directory` this link's modules go. LLVM's
/// cache key omits its own command line options (`-inline-threshold=`,
/// `-basic-block-sections=`), so modules compiled under others must not be
/// found: links that pass any keep a subdirectory named for them, and for
/// the contents of a file one names (a list of basic block sections).
pub fn cache_namespace(directory: PathBuf, options: &[String]) -> Option<PathBuf> {
    let mut key = Vec::new();
    // Not a `sample-profile=`: its contents are in LLVM's key.
    for option in options.iter().filter(|option| option.starts_with('-') || option.starts_with("cs-profile-path=")) {
        key.extend_from_slice(option.as_bytes());
        key.push(0);
        if let Some((_, value)) = option.split_once('=')
            && Path::new(value).is_file()
        {
            key.extend_from_slice(&bald_sha256::sha256(&std::fs::read(value).ok()?));
        }
    }
    if key.is_empty() {
        return Some(directory);
    }
    let digest: String = bald_sha256::sha256(&key).iter().map(|byte| format!("{byte:02x}")).collect();
    let directory = directory.join(format!("bald-options-{digest}"));
    std::fs::create_dir_all(&directory).ok()?;
    Some(directory)
}

#[derive(Debug, PartialEq, Eq)]
pub enum Effect<'a> {
    CodegenOnly,
    ReadsProfile(&'a str),
    Decline,
}
pub fn classify(option: &str) -> Effect<'_> {
    if PURE.contains(&option)
        || PURE_PREFIXES.iter().any(|prefix| option.starts_with(prefix))
        || amdgpu_codegen(option)
        || matches!(bald_lto_control::Control::parse(option), Some(bald_lto_control::Control::UnifiedLto(_)))
    {
        return Effect::CodegenOnly;
    }
    option.strip_prefix("sample-profile=").filter(|path| !path.is_empty()).map_or(Effect::Decline, Effect::ReadsProfile)
}

#[cfg(test)]
mod tests {
    use super::{Effect, classify};

    #[test]
    fn hip_codegen_settings_do_not_admit_other_amdgpu_options() {
        for option in [
            "-amdgpu-early-inline-all=true",
            "-amdgpu-function-calls=false",
            "-amdgpu-internalize-symbols",
            "--amdgpu-kernarg-preload-count=16",
        ] {
            assert_eq!(classify(option), Effect::CodegenOnly, "{option}");
        }
        for option in [
            "-amdgpu-early-inline-all=path",
            "-amdgpu-function-calls-file=path",
            "--amdgpu-kernarg-preload-count",
            "--amdgpu-kernarg-preload-count=-1",
            "-amdgpu-dump-code",
        ] {
            assert_eq!(classify(option), Effect::Decline, "{option}");
        }
    }

    #[test]
    fn clang_options_are_pure_and_side_outputs_decline() {
        for option in ["mcpu=x86-64", "O2", "thinlto", "-function-sections=1", "cache-dir=/tmp/c", "jobs=4"] {
            assert_eq!(classify(option), Effect::CodegenOnly, "{option}");
        }
        assert_eq!(classify("sample-profile=/p/a.prof"), Effect::ReadsProfile("/p/a.prof"));
        for option in [
            "save-temps",
            "bald-save-temps=all",
            "obj-path=/tmp/x.o",
            "emit-llvm",
            "bald-lld-emit-asm",
            "thinlto-index-only",
            "opt-remarks-filename=r.yaml",
            "dwo_dir=/tmp/d",
            "debug-pass-manager",
            "basic-block-sections=/tmp/list",
            "cs-profile-path=/p/cs.prof",
            "-pass-remarks=inline",
            "sample-profile=",
        ] {
            assert_eq!(classify(option), Effect::Decline, "{option}");
        }
    }
}
