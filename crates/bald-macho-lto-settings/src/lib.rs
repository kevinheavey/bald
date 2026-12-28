//! What ld.lld's LTO options and ld64's cache pruning ask of Mach-O LTO.
//! Each is taken in the gold-plugin spelling `bald-lld-lto-options` gives
//! it; one Mach-O LTO cannot honor is refused, not dropped.

use anyhow::{Result, bail, ensure};
use bald_args_macho::MachoArgs;
use bald_llvm_lto_adapter::adapter::Options;

#[derive(Default)]
pub struct LtoSettings {
    /// Code generation and ThinLTO index controls for the helper.
    pub adapter: Options,
    /// `--thinlto-jobs`: ThinLTO's backend threads.
    pub threads: Option<usize>,
    /// LLVM options the plugin spelling passes on (`-basic-block-sections=`).
    pub backend: Vec<String>,
}

impl LtoSettings {
    /// Whether these need the resolution helper, which libLTO's C API (all
    /// Xcode's libLTO offers) cannot stand in for.
    pub fn need_helper(&self) -> bool {
        let options = &self.adapter;
        options.codegen_level.is_some()
            || options.partitions.is_some()
            || options.index_only.enabled()
            || options.emit_imports
            || options.prefix_replace.is_some()
            || options.suffix_replace.is_some()
            || options.debug_pass_manager
            || options.save_temps
            || options.profiles.is_some()
            || options.emit_llvm
    }
}

/// The settings `args` ask for, or why one cannot be honored.
pub fn settings(args: &MachoArgs) -> Result<LtoSettings> {
    let mut settings = LtoSettings::default();
    settings.adapter.codegen_level = args.lto_cgo;
    let mut policies = Vec::new();
    for (given, options) in &args.lld_lto {
        // The positive spelling restores LLVM's default and has no plugin option.
        if matches!(given.as_str(), "--pgo-warn-mismatch" | "--lto-pgo-warn-mismatch") {
            settings.backend.retain(|arg| arg != "-no-pgo-warn-mismatch");
        }
        for option in bald_lto_control::native::options(options.iter().map(String::as_str)) {
            let key = option.name;
            let value = option.value.unwrap_or("");
            let adapter = &mut settings.adapter;
            match key {
                "thinlto-index-only" => {
                    adapter.index_only.request(option.value.map(std::path::Path::new));
                }
                "thinlto-emit-imports-files" => adapter.emit_imports = true,
                "thinlto-prefix-replace" => adapter.prefix_replace = Some(value.to_owned()),
                "thinlto-object-suffix-replace" => adapter.suffix_replace = Some(value.to_owned()),
                "debug-pass-manager" => adapter.debug_pass_manager = true,
                "disable-verify" => settings.backend.push("-disable-llvm-verifier".into()),
                "emit-llvm" => adapter.emit_llvm = true,
                "save-temps" => adapter.save_temps = true,
                "-mcpu" => {
                    settings.backend.retain(|arg| !arg.starts_with("-mcpu="));
                    settings.backend.push(option.spelling.to_owned());
                }
                "lto-partitions" => adapter.partitions = value.parse().ok(),
                "cs-profile-generate" => adapter.profiles.get_or_insert_with(Default::default).generate_cs = true,
                "cs-profile-path" => {
                    adapter.profiles.get_or_insert_with(Default::default).cs_profile = Some(value.into())
                }
                "sample-profile" => adapter.profiles.get_or_insert_with(Default::default).sample = Some(value.into()),
                "cache-policy" => policies.push(value),
                "jobs" if value == "all" => {
                    settings.threads = std::thread::available_parallelism().ok().map(Into::into)
                }
                "jobs" => settings.threads = value.parse().ok().filter(|&jobs| jobs > 0),
                // LLVM's own options, which the plugin passes to LLVM.
                _ if key.starts_with('-') => settings.backend.push(option.spelling.to_owned()),
                _ => bail!("{given} is not supported for Mach-O LTO by bald: {}", unsupported(key)),
            }
        }
    }
    ensure!(
        settings.adapter.index_only.list().is_some()
            || !settings
                .adapter
                .prefix_replace
                .as_deref()
                .is_some_and(|prefix| bald_lto_control::native::needs_module_list(prefix.as_bytes())),
        "ThinLTO native prefix requires --thinlto-index-only=FILE"
    );
    if !policies.is_empty() {
        settings.adapter.cache_policy = Some(policies.join(":"));
    }
    Ok(settings)
}

/// Why Mach-O LTO cannot do what the plugin option `key` asks.
fn unsupported(key: &str) -> &'static str {
    match key {
        "emit-asm" => "ld64.lld does not take it either",
        "cache-dir" => "ld64 names the cache directory with -cache_path_lto",
        "obj-path" => "ld64 names the object file with -object_path_lto",
        "whole-program-visibility" => "LTO keeps the bitcode's own visibility",
        _ => "the LTO helper does not take it",
    }
}

#[test]
fn profiles_require_the_resolution_helper() {
    let mut args = MachoArgs::default();
    assert!(!settings(&args).unwrap().need_helper());
    for option in ["cs-profile-generate", "cs-profile-path=run.profdata", "sample-profile=sample.txt"] {
        args.lld_lto = vec![(option.into(), vec![option.into()])];
        assert!(settings(&args).unwrap().need_helper(), "{option}");
    }
}
