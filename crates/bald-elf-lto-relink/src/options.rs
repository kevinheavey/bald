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

/// Where in the ThinLTO cache `directory` this link's modules go. LLVM's
/// cache key omits its own command line options (`-inline-threshold=`,
/// `-basic-block-sections=`), so modules compiled under others must not be
/// found: links that pass any keep a subdirectory named for them, and for
/// the contents of a file one names (a list of basic block sections). This
/// holds for a directory the command line names as for one Bald chose.
pub fn cache_namespace(directory: PathBuf, options: &[String]) -> Option<PathBuf> {
    /// What LTO does anyway: compiler drivers pass these for `-ffunction-sections`.
    const DEFAULTS: &[&str] = &["-function-sections", "-function-sections=1", "-data-sections", "-data-sections=1"];
    let mut key = Vec::new();
    // Not a `sample-profile=`: its contents are in LLVM's key.
    for option in options.iter().filter(|option| {
        option.starts_with('-') && !DEFAULTS.contains(&option.as_str())
            || option.starts_with("cs-profile-path=")
            || option.starts_with("basic-block-sections=")
    }) {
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
    use super::{Effect, cache_namespace, classify};

    /// Modules compiled under one profile or list must not be found under
    /// another, though the option names the same file.
    #[test]
    fn a_named_files_contents_choose_the_cache_directory() {
        let root = std::env::temp_dir().join(format!("bald-lto-namespace-{}", std::process::id()));
        std::fs::create_dir_all(&root).unwrap();
        let named = root.join("named");
        let place = |option: &str, contents: &str| {
            std::fs::write(&named, contents).unwrap();
            let options = [format!("{option}={}", named.display())];
            let place = cache_namespace(root.clone(), &options).unwrap();
            assert!(place.is_dir());
            place
        };
        for option in ["cs-profile-path", "-basic-block-sections", "-any-option"] {
            let first = place(option, "one");
            assert_ne!(first, root, "{option}");
            assert_ne!(first, place(option, "two"), "{option}");
            assert_eq!(first, place(option, "one"), "{option}");
        }
        // LLVM's own key has these.
        assert_eq!(place("sample-profile", "one"), root);
        assert_eq!(cache_namespace(root.clone(), &["O2".into()]).as_ref(), Some(&root));
        std::fs::remove_dir_all(&root).unwrap();
    }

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
