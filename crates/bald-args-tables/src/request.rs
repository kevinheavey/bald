//! Options about warnings and exports, for the driver that follows GNU ld. The
//! parser passes on what they ask for after the words that `bald-args-plain` reads.
use bald_args_exports::{Export, Source};
use bald_args_state::{CommonState, ElfDynamicState, ElfLinkState};

pub enum Request {
    /// Show no warnings, and link in spite of undefined names.
    Quiet,
    FatalWarnings(bool),
    /// Export data only.
    ListData,
    ListCppNew,
    ListCppTypeinfo,
}

impl Request {
    pub fn parse(arg: &str) -> Option<Self> {
        Some(match arg {
            "-w" | "--no-warnings" => Self::Quiet,
            "--fatal-warnings" => Self::FatalWarnings(true),
            "--no-fatal-warnings" => Self::FatalWarnings(false),
            "--dynamic-list-data" => Self::ListData,
            "--dynamic-list-cpp-new" => Self::ListCppNew,
            "--dynamic-list-cpp-typeinfo" => Self::ListCppTypeinfo,
            _ => return None,
        })
    }

    pub fn set(self, common: &mut CommonState<'_>, link: &mut ElfLinkState, dynamic: &mut ElfDynamicState) {
        match self {
            Self::Quiet => {
                common.args.no_warnings = true;
                common.args.fatal_warnings = false;
                link.unresolved_diagnostics.retain_output();
            }
            Self::FatalWarnings(on) => common.args.fatal_warnings = on,
            Self::ListData => {
                dynamic.args.dynamic_list_symbolic = true;
                dynamic.args.dynamic_data = true;
                dynamic.exports.push(Export::Data);
            }
            Self::ListCppNew => {
                dynamic.args.dynamic_list_symbolic = true;
                dynamic.exports.push(Export::CppNew);
            }
            Self::ListCppTypeinfo => {
                dynamic.args.dynamic_list_symbolic = true;
                dynamic.exports.push(Export::CppTypeinfo);
            }
        }
    }
}

/// Apply an option with a value. The result says whether it is one of these.
/// `dirs` counts the search directories before it.
pub fn valued(option: &str, value: &str, dirs: usize, dynamic: &mut ElfDynamicState) -> bool {
    match option {
        "--version-script" => dynamic.exports.push(Export::Versions(Source { path: value.into(), dirs })),
        "--dynamic-list" => {
            dynamic.args.dynamic_list_symbolic = true;
            dynamic.exports.push(Export::List(Source { path: value.into(), dirs }));
        }
        "--export-dynamic-symbol-list" => dynamic.exports.push(Export::List(Source { path: value.into(), dirs })),
        "--export-dynamic-symbol" => dynamic.exports.push(Export::Pattern(value.into())),
        // The other handler splits a list of archives.
        "--exclude-libs" if single(value) => dynamic.args.exclude_libs.push(value.into()),
        _ => return false,
    }
    true
}

fn single(value: &str) -> bool {
    !value.is_empty() && value.split_once(',').is_none() && value.split_once(':').is_none()
}
