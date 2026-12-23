//! Options that replace one request and leave every other as it was. Only
//! `-undefined` reads an operand.
use anyhow::Result;
use bald_args_common::IcfArg;
use bald_args_macho::{MachoArgs, UndefinedTreatment};
use bald_args_state::{IcfRequest, PrintRequest};

/// The start of the warning about an `--icf=` mode that a later option replaces.
pub const UNKNOWN_ICF: &str = "unknown --icf=OPTION ";

pub fn take<'arg, I: Iterator<Item = &'arg str>>(
    arg: &str,
    argv: &mut I,
    macho: &mut MachoArgs,
    icf: &mut IcfRequest,
    print: &mut Option<PrintRequest>,
) -> Result<bool> {
    match arg {
        "-help" if macho.uses_macho_options() => *print = Some(PrintRequest::Help),
        "--call-graph-profile-sort" if macho.ld64_syntax => macho.no_call_graph_profile_sort = false,
        "--no-call-graph-profile-sort" if macho.ld64_syntax => macho.no_call_graph_profile_sort = true,
        "-objc_stubs_small" => macho.objc_stubs_small = true,
        "-objc_stubs_fast" => macho.objc_stubs_small = false,
        "-dead_strip" => macho.dead_strip = true,
        "-demangle" => macho.demangle = true,
        "-keep_private_externs" => macho.keep_private_externs = true,
        // ld64 deduplicates identical unobservable functions at -O1 and
        // above; clang passes -no_deduplicate at -O0.
        "-no_deduplicate" | "--icf=none" => {
            if arg == "--icf=none" {
                macho.warnings.retain(|warning| !warning.starts_with(UNKNOWN_ICF));
            }
            macho.deduplicate = Some(false);
            *icf = IcfRequest::Mode(IcfArg::None);
        }
        "-deduplicate" => macho.deduplicate = Some(true),
        // The library resolver already searches all file types per directory.
        "-search_paths_first" => macho.search_dylibs_first = false,
        "-search_dylibs_first" => macho.search_dylibs_first = true,
        "-headerpad_max_install_names" => macho.headerpad_max = true,
        // These ask the linker to report more, not to build anything different.
        "-warn_duplicate_libraries" => macho.warn_duplicate_libraries = true,
        "-no_warn_duplicate_libraries" => macho.warn_duplicate_libraries = false,
        "-warn_unused_dylibs" => macho.warn_unused_dylibs = true,
        "-no_warn_unused_dylibs" => macho.warn_unused_dylibs = false,
        // Namespace and undefined-symbol treatment are independent. The
        // last namespace option wins without changing the error policy.
        "-twolevel_namespace" => macho.flat_namespace = false,
        "-flat_namespace" => macho.flat_namespace = true,
        // `-undefined`: `error` (the default), `dynamic_lookup` (bind at runtime
        // by flat lookup, as Python C extensions are linked), or
        // `suppress`/`warning`, both "do not fail", which ld64 accepts only with
        // -flat_namespace.
        "-undefined" | "--undefined-treatment" => {
            let treatment = bald_args_values::required_value(argv, arg)?;
            macho.undefined = match treatment {
                "error" => UndefinedTreatment::Error,
                "dynamic_lookup" => UndefinedTreatment::DynamicLookup,
                "suppress" => UndefinedTreatment::Suppress,
                "warning" => UndefinedTreatment::Warning,
                other => {
                    // ld64.lld falls back to the default rather than keep an earlier treatment.
                    macho.warnings.push(format!("unknown -undefined TREATMENT '{other}', defaulting to 'error'"));
                    UndefinedTreatment::Error
                }
            };
        }
        "-no_fixup_chains" => macho.fixup_chains = Some(false),
        "-fixup_chains" => macho.fixup_chains = Some(true),
        "-ignore_optimization_hints" => macho.ignore_optimization_hints = true,
        "-adhoc_codesign" => macho.no_adhoc_codesign = Some(false),
        "-no_adhoc_codesign" => macho.no_adhoc_codesign = Some(true),
        "-add_source_version" => macho.source_version_command = Some(true),
        "-no_source_version" => macho.source_version_command = Some(false),
        "-version_load_command" => macho.version_load_command = true,
        "-no_compact_unwind" => macho.no_compact_unwind = true,
        "-application_extension" => macho.app_extension_safe = true,
        "-no_application_extension" => macho.app_extension_safe = false,
        "-mark_dead_strippable_dylib" => macho.dead_strippable_dylib = true,
        "-dead_strip_dylibs" => macho.dead_strip_dylibs = true,
        "-no_uuid" => macho.no_uuid = true,
        "-no_function_starts" => macho.no_function_starts = Some(true),
        _ => return Ok(false),
    }
    Ok(true)
}
