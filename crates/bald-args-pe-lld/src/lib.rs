pub mod versions;
use anyhow::{Result, bail};
use bald_args_diagnostics::Diagnostics;
use bald_args_pe_options::slash;
use bald_args_state::ParseState;
use bald_driver_options::Driver;

/// After a failed grammar lookup, use the original prefix. An unmatched
/// slash word names an input, while lld-link ignores an unknown switch.
#[cold]
pub fn unmatched_coff_input(word: &str, diagnostics: &Diagnostics) -> Result<bool> {
    if word == "-" || word.starts_with('/') && std::path::Path::new(word).is_file() {
        return Ok(true);
    }
    if word.starts_with('/') {
        bail!("unknown option {}", word.split(':').next().unwrap_or(word));
    }
    diagnostics.warn(format_args!("ignoring unknown argument '{word}'"));
    Ok(false)
}

/// Read `options` as lld-link's. The command line's own options keep their
/// syntax: for ld.lld a later `-Map x` is no `/map`.
pub fn forward_options(
    options: impl AsRef<[String]>,
    state: &mut ParseState<'_>,
    diagnostics: &Diagnostics,
    flags: &mut slash::Flags,
) -> Result<()> {
    let mut options = options.as_ref().iter().map(String::as_str);
    let lld_link = state.pe.lld_link;
    while let Some(option) = options.next() {
        if option.starts_with(['-', '/']) && !slash::is_nested_absolute_path(option) {
            if bald_args_coff_error_limit::handle(option, true, state, diagnostics) {
                continue;
            }
            // As for direct lld-link arguments, check the spelling before
            // any handler can claim it. /base and /base: are different.
            if bald_driver_options::validate(Driver::Coff, option).is_none() {
                if unmatched_coff_input(option, diagnostics)? {
                    state.input.push_file(option.to_owned());
                }
                continue;
            }
            let slash_option = bald_driver_options::normalize_coff(Driver::Coff, option).or_else(|| {
                option.strip_prefix('-').filter(|name| !name.starts_with('-')).map(|name| format!("/{name}"))
            });
            let option = slash_option.as_deref().unwrap_or(option);
            if slash::handle(option, state, diagnostics, flags)?
                || bald_args_lto::handle(option, &mut options, state, true)?
            {
                continue;
            }
            slash::check_input(option)?;
        }
        state.input.push_file(option.to_owned());
    }
    state.pe.lld_link = lld_link;
    Ok(())
}

/// MinGW appends forwarded lld-link arguments after its translated options.
pub fn finish_xlink(
    options: Vec<String>,
    state: &mut ParseState<'_>,
    diagnostics: &Diagnostics,
    flags: &mut slash::Flags,
) -> Result<()> {
    if options.is_empty() {
        return Ok(());
    }
    bald_args_pe_compat::mingw_guard(&mut state.pe, |warning| {
        diagnostics.mingw_driver_warning(format_args!("{warning}"));
    });
    state.pe.mingw_guard = (None, None);
    // The MinGW driver implicitly adds /DEBUG:DWARF, adjusted by -s/-S.
    state.pe.debug_dwarf = !state.common.args.strip_all && !state.common.args.strip_debug;
    state.pe.debug_symtab = !state.common.args.strip_all && (state.pe.pdb.is_none() || state.common.args.strip_debug);
    let options = if options.iter().any(|option| option.starts_with('@')) {
        let expanded = bald_response::Arguments::from_lld_link_options(&options)?;
        let hash = expanded
            .iter()
            .flat_map(|option| option.bytes().chain([0]))
            .fold(0xcbf2_9ce4_8422_2325u64, |hash, byte| (hash ^ u64::from(byte)).wrapping_mul(0x100_0000_01b3));
        state.common.aux_hash = state.common.aux_hash.rotate_left(5) ^ hash;
        expanded.iter().map(str::to_owned).collect()
    } else {
        options
    };
    forward_options(options, state, diagnostics, flags)?;
    // A forwarded /pdb alone only names the file. /debug:none cancels it.
    if !state.pe.debug {
        state.pe.pdb = None;
    }
    if flags.explicit_debug {
        state.common.args.strip_all = !state.pe.debug_dwarf && !state.pe.debug_symtab;
        state.common.args.strip_debug = !state.pe.debug_dwarf && state.pe.debug_symtab;
    }
    Ok(())
}

#[derive(Default)]
pub enum BuildId {
    #[default]
    Implicit,
    Enabled,
    Disabled,
    Style(String),
}
impl BuildId {
    pub fn finish(self, default: bool, diagnostics: &bald_args_diagnostics::Diagnostics) -> bool {
        match self {
            Self::Implicit => default,
            Self::Enabled => true,
            Self::Disabled => false,
            Self::Style(style) => {
                diagnostics.mingw_driver_warning(format_args!(
                    "unsupported build id hashing: {style}, using default hashing."
                ));
                true
            }
        }
    }
}

/// ld.lld's MinGW driver warns that the last `-rpath` has no effect, naming
/// it as given when its value is separate and as `--rpath` when joined.
pub fn rpath_spelling(arg: &str) -> Option<&'static str> {
    match arg {
        "-rpath" => Some("-rpath"),
        "--rpath" => Some("--rpath"),
        _ if arg.starts_with("-rpath=") || arg.starts_with("--rpath=") => Some("--rpath"),
        _ => None,
    }
}

pub fn handle(arg: &str, original: &str, build_id: &mut BuildId) -> Result<bool> {
    if arg == "--build-id" {
        *build_id = BuildId::Enabled;
        return Ok(true);
    }
    if let Some(style) = arg.strip_prefix("--build-id=") {
        *build_id = if style == "none" { BuildId::Disabled } else { BuildId::Style(style.to_owned()) };
        return Ok(true);
    }
    let name = arg.split('=').next().unwrap_or(arg);
    let original_name = original.split('=').next().unwrap_or(original);
    if matches!(name, "--start-group" | "--end-group" | "-(" | "-)" | "--full-shutdown") {
        return Ok(true);
    }
    let refused = |name| {
        matches!(
            name,
            "--defsym"
                | "--disable-large-address-aware"
                | "-M"
                | "--print-map"
                | "--allow-shlib-undefined"
                | "--no-isolation"
                | "--no-bind"
                | "--forceinteg"
                | "--wdmdriver"
                | "--exclude-libs"
                | "--trace"
                | "--trace-symbol"
                | "--Bshareable"
                | "--color-diagnostics"
                | "--no-color-diagnostics"
                | "--add-stdcall-alias"
        )
    };
    if refused(name) || refused(original_name) {
        bail!("unknown argument: {original}");
    }
    if let Some(option) = arg.strip_prefix("--plugin-opt=").or_else(|| arg.strip_prefix("-plugin-opt=")) {
        return bald_args_pe_compat::ignore_mingw_plugin_option(option);
    }
    Ok(false)
}
