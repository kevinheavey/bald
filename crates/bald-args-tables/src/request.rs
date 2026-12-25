//! Options about warnings and exports, for the driver that follows GNU ld. The
//! parser passes on what they ask for after the words that `bald-args-plain` reads.
use crate::hint::Hint;
use bald_args_exports::{Definition, Export, Source};
use bald_args_state::{CommonState, ElfDynamicState, ElfLayoutState, ElfLinkState, InputState, OptimizationState};
use bald_args_values::magic_mode;
use bald_args_words::number::number;

pub enum Request {
    /// Show no warnings, and link in spite of undefined names.
    Quiet,
    FatalWarnings(bool),
    /// Export data only.
    ListData,
    ListCppNew,
    ListCppTypeinfo,
    /// Section GC keeps what other modules can use.
    KeepExported,
    /// `-n`, `-N`, `--no-nmagic` and `--no-omagic`: whether to load whole pages.
    Pages {
        omagic: bool,
        on: bool,
    },
    /// `--package-metadata` without a text.
    NoPackage,
    /// `--error-execstack` and `--error-rwx-segments`: refuse such a link.
    StackIsError,
    WritableCodeIsError,
    /// `--copy-dt-needed-entries`: the libraries after it bring those that they need.
    AllLibraries,
    Hint(Hint),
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
            "--gc-keep-exported" => Self::KeepExported,
            "-n" | "--nmagic" => Self::Pages { omagic: false, on: true },
            "-N" | "--omagic" => Self::Pages { omagic: true, on: true },
            "--no-nmagic" => Self::Pages { omagic: false, on: false },
            "--no-omagic" => Self::Pages { omagic: true, on: false },
            "--package-metadata" => Self::NoPackage,
            "--error-execstack" => Self::StackIsError,
            "--error-rwx-segments" => Self::WritableCodeIsError,
            "--copy-dt-needed-entries" | "--add-needed" => Self::AllLibraries,
            _ => Self::Hint(Hint::parse(arg)?),
        })
    }

    pub fn set(
        self,
        input: &mut InputState<'_>,
        common: &mut CommonState<'_>,
        layout: &mut ElfLayoutState,
        link: &mut ElfLinkState,
        dynamic: &mut ElfDynamicState,
        optimization: &mut OptimizationState,
    ) {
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
            Self::KeepExported => link.args.gc_keep_exported = true,
            Self::Pages { omagic, on } => {
                let lld = common.mode.lld();
                match (omagic, on) {
                    (false, false) => magic_mode::<false, false>(layout, lld),
                    (false, true) => magic_mode::<false, true>(layout, lld),
                    (true, false) => magic_mode::<true, false>(layout, lld),
                    (true, true) => magic_mode::<true, true>(layout, lld),
                }
                // A loader can't map such an image, so no shared library can follow.
                if on {
                    input.link_static = true;
                }
            }
            Self::NoPackage => layout.args.package_metadata = None,
            Self::StackIsError => link.reports.stack_error = Some(true),
            Self::WritableCodeIsError => link.reports.writable_code_error = Some(true),
            Self::AllLibraries => input.copy_needed = true,
            Self::Hint(hint) => hint.set(input, common, layout, link, optimization),
        }
    }
}

/// Apply an option with a value. The result says whether it is one of these.
pub fn valued(option: &str, value: &str, input: &InputState<'_>, dynamic: &mut ElfDynamicState) -> bool {
    let dirs = input.lib_dirs.len();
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
        "--format" if ordinary(value) => dynamic.exports.push(Export::InputFormat(input.inputs.len())),
        "--oformat" if ordinary(value) => dynamic.exports.push(Export::OutputFormat(value.into())),
        // These only tune GNU ld. The other handlers report what is no number.
        "--gpsize" | "--max-cache-size" if number(value).is_some() => {}
        "--hash-size" if number(value).is_some_and(|size| size != 0) => {}
        "--flto-partition" => {}
        "--defsym" => return define(value, input, dynamic),
        _ => return false,
    }
    true
}

/// The names of the format that needs no conversion.
fn ordinary(format: &str) -> bool {
    matches!(format, "elf64-x86-64" | "default")
}

/// Note `NAME=NUMBER`. The other handler reads other names and expressions.
fn define(text: &str, input: &InputState<'_>, dynamic: &mut ElfDynamicState) -> bool {
    let Some((name, digits)) = text.split_once('=') else { return false };
    let Some(value) = number(digits) else { return false };
    if name.is_empty() || !name.bytes().all(plain) || name.as_bytes()[0].is_ascii_digit() {
        return false;
    }
    let (position, group) = (input.inputs.len(), input.group());
    dynamic.exports.push(Export::Definition(Definition { name: name.into(), value, position, group }));
    true
}

fn plain(byte: u8) -> bool {
    matches!(byte, b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_' | b'.' | b'$')
}

fn single(value: &str) -> bool {
    !value.is_empty() && value.split_once(',').is_none() && value.split_once(':').is_none()
}
