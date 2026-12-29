//! Feed command-line directives through the same extraction/resolution path as COFF .drectve.

use anyhow::{Context, Result, ensure};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_pe_warning::Warning;

/// Do not silently discard behavior-changing compiler directives. Report all
/// unsupported kinds together so a large application does not require one
/// expensive replay per previously ignored switch.
/// lld-link refuses a bare token (an empty name); GNU ld warns and skips it.
/// Returns the warnings, which it has printed, for the relinks to repeat.
pub fn validate(
    par: &bald_par::Par,
    objects: &[bald_coff::CoffObject<'_>],
    gnu: bool,
    native_msvc: bool,
    diagnostics: &bald_args_diagnostics::Diagnostics,
) -> Result<Vec<Warning>> {
    let mut unsupported = std::collections::BTreeMap::new();
    let mut warnings = Vec::new();
    let mut warn = |warning: Warning| {
        diagnostics.warn(format_args!("{warning}"));
        warnings.push(warning);
    };
    if gnu {
        // GNU warns in object order.
        for object in objects {
            check(object, gnu, native_msvc, &mut warn, &mut |lower, name| {
                unsupported.entry(lower).or_insert(name);
            })?;
        }
    } else {
        // lld-link only fails, so read every object's directives at once
        // (serially, 20 ms of Chromium's link): the first object's error
        // wins, and each unsupported option names its first object.
        use rayon::prelude::*;
        let found: Vec<(Vec<Warning>, Result<Unsupported<'_>>)> = par
            .iter(objects)
            .map(|object| {
                let (mut warned, mut found) = (Vec::new(), Vec::new());
                let checked =
                    check(object, gnu, native_msvc, &mut |warning| warned.push(warning), &mut |lower, name| {
                        found.push((lower, name));
                    });
                (warned, checked.map(|()| found))
            })
            .collect();
        for (warned, found) in found {
            warned.into_iter().for_each(&mut warn);
            for (lower, name) in found? {
                unsupported.entry(lower).or_insert(name);
            }
        }
    }
    ensure!(
        unsupported.is_empty(),
        "unsupported COFF directives: {}",
        unsupported
            .iter()
            .map(|(name, object)| format!("/{} in {object}", String::from_utf8_lossy(name)))
            .collect::<Vec<_>>()
            .join("; ")
    );
    Ok(warnings)
}

/// Unsupported option names, lowercase, each with an object naming it.
type Unsupported<'o> = Vec<(Vec<u8>, &'o String)>;

/// One object's directives: its errors, its GNU warnings, and the lowercase
/// names of options lld-link mode does not support, with the object's name.
fn check<'o>(
    object: &'o bald_coff::CoffObject<'_>,
    gnu: bool,
    native_msvc: bool,
    warn: &mut dyn FnMut(Warning),
    unsupported: &mut dyn FnMut(Vec<u8>, &'o String),
) -> Result<()> {
    if gnu && !bald_coff_types::SyntheticObject::from_options(&object.name) {
        // GNU ld quotes the option with the blanks that follow it.
        bald_pe_gnu_directives::unrecognized(object, |text| {
            warn(Warning::Directive {
                file: object.name.clone(),
                text: format!(".drectve `{}' unrecognized", String::from_utf8_lossy(text)),
            });
        });
        return Ok(());
    }
    for (name, value) in object.directives() {
        if name.is_empty()
            && let Some(value) = value
        {
            ensure!(gnu, "{} is not allowed in .drectve ({})", String::from_utf8_lossy(value), object.name);
            continue;
        }
        if gnu && matches!(name, b"heap" | b"attr") {
            continue;
        }
        use bald_coff_directive_option::DirectiveOption as Directive;
        // Image settings (`entry`, `subsystem`, `stack`, `release`) are
        // taken by `image_settings`; `exclude-symbols` are MinGW
        // auto-export exclusions, as emitted by rustc; `aligncomm` applies
        // when commons are laid out; and LLD accepts the compiler's
        // annotations (`editandcontinue` to `inferasanlibs`) and, as link.exe
        // does, `/INCREMENTAL` as no-ops.
        let option = Directive::of(name);
        if native_msvc
            && option == Some(Directive::Merge)
            && let Some(value) = value
            && let Some(at) = value.iter().position(|&c| c == b'=')
        {
            ensure!(value[..at] != value[at + 1..], "cyclic /MERGE directives: {}", String::from_utf8_lossy(value));
        }
        if !gnu && let Some(option) = option {
            check_value(option, name, value, &object.name, native_msvc)?;
            // An ARM64EC image has one view, so its functions have one address.
            if option == Directive::Arm64xSameAddress && !bald_coff_types::is_arm64ec(object.header.machine) {
                warn(
                    format!(
                        "/{}: is not allowed in non-ARM64EC files ({})",
                        String::from_utf8_lossy(name),
                        object.name
                    )
                    .into(),
                );
            }
        }
        if option.is_some_and(|option| !matches!(option, Directive::Heap | Directive::Attr)) {
            continue;
        }
        let lower = name.to_ascii_lowercase();
        if gnu {
            warn(format!("unrecognized .drectve /{} in {}", String::from_utf8_lossy(name), object.name).into());
            continue;
        }
        unsupported(lower, &object.name);
    }
    Ok(())
}

/// As lld-link's option table: an option that needs a value is not one
/// without it, nor is a flag given one. Those no pass reads a value of
/// would otherwise be dropped silently.
fn check_value(
    option: bald_coff_directive_option::DirectiveOption,
    name: &[u8],
    value: Option<&[u8]>,
    object: &str,
    native_msvc: bool,
) -> Result<()> {
    use bald_coff_directive_option::DirectiveOption as Directive;
    let allowed = match option {
        Directive::Include
        | Directive::Export
        | Directive::AlternateName
        | Directive::DefaultLib
        | Directive::FailIfMismatch
        | Directive::ManifestDependency
        | Directive::ExcludeSymbols
        | Directive::AlignComm
        | Directive::GuardSym
        | Directive::Arm64xSameAddress => value.is_some(),
        Directive::Release | Directive::EditAndContinue | Directive::ThrowingNew => value.is_none(),
        // lld-link has no `:YES`, which RAD's linker takes for the bare option.
        Directive::InferAsanLibs => value
            .is_none_or(|value| value.eq_ignore_ascii_case(b"no") || native_msvc && value.eq_ignore_ascii_case(b"yes")),
        // Their readers refuse a missing value; /INCREMENTAL is link.exe's.
        Directive::NoDefaultLib
        | Directive::Section
        | Directive::Merge
        | Directive::DisallowLib
        | Directive::Entry
        | Directive::Subsystem
        | Directive::Stack
        | Directive::Incremental
        | Directive::Heap
        | Directive::Attr => true,
    };
    let text = |bytes| String::from_utf8_lossy(bytes).into_owned();
    ensure!(
        allowed,
        "/{}{} is not allowed in .drectve ({object})",
        text(name),
        value.map(|value| format!(":{}", text(value))).unwrap_or_default()
    );
    ensure!(
        option != Directive::AlignComm
            || value.is_none_or(|value| bald_coff_directive_option::common_alignment(value).is_some()),
        "{object}: /aligncomm: invalid argument: {}",
        text(value.unwrap_or_default())
    );
    Ok(())
}

/// The image settings lld-link takes from `.drectve` (`#pragma
/// comment(linker, ...)`), the last of each winning.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct ImageSettings {
    /// `/ENTRY`. A command-line `/ENTRY` wins over it.
    pub entry: Option<String>,
    /// `/SUBSYSTEM`, which replaces the command line's; `Some(None)` is
    /// DEFAULT, which leaves the subsystem to inference.
    subsystem: Option<Option<bald_args_pe::Subsystem>>,
    /// A `/SUBSYSTEM` version, which sets the OS version too.
    pub subsystem_version: Option<(u16, u16)>,
    /// `/STACK` reserve and commit, which replace the command line's.
    pub stack_reserve: Option<u64>,
    pub stack_commit: Option<u64>,
    heap_reserve: Option<u64>,
    heap_commit: Option<u64>,
    /// `/RELEASE`: write the checksum.
    pub release: bool,
}

impl ImageSettings {
    /// The subsystem the link uses: the directives', else `command_line`'s.
    pub fn subsystem(&self, command_line: Option<bald_args_pe::Subsystem>) -> Option<bald_args_pe::Subsystem> {
        self.subsystem.unwrap_or(command_line)
    }
}

/// GNU's -stack/-heap commands use DEF number semantics and override .def/CLI.
pub fn gnu_image_settings<'a>(objects: impl IntoIterator<Item = &'a bald_coff::CoffObject<'a>>) -> ImageSettings {
    let model = bald_pe_gnu_directives::settings(objects);
    ImageSettings {
        stack_reserve: model.stack.image().map(|value| value.0),
        stack_commit: model.stack.image().and_then(|value| value.1),
        heap_reserve: model.heap.image().map(|value| value.0),
        heap_commit: model.heap.image().and_then(|value| value.1),
        ..ImageSettings::default()
    }
}

pub fn override_gnu_sizes(
    settings: &ImageSettings,
    pe32: bool,
    stack: (&mut u64, &mut u64),
    heap: (&mut u64, &mut u64),
) {
    for (value, target) in [
        (settings.stack_reserve, stack.0),
        (settings.stack_commit, stack.1),
        (settings.heap_reserve, heap.0),
        (settings.heap_commit, heap.1),
    ] {
        if let Some(value) = value {
            *target = if pe32 { u64::from(value as u32) } else { value };
        }
    }
}

/// Read the `/ENTRY`, `/SUBSYSTEM`, `/STACK` and `/RELEASE` directives of
/// `objects`, in order.
pub fn image_settings<'a, O>(par: &bald_par::Par, objects: &[O]) -> Result<ImageSettings>
where
    O: std::ops::Deref<Target = bald_coff::CoffObject<'a>> + Sync,
{
    use bald_coff_directive_option::DirectiveOption as Directive;
    use rayon::prelude::*;
    let kind = |name: &[u8]| {
        let mut kinds = [Directive::Entry, Directive::Subsystem, Directive::Stack, Directive::Release].into_iter();
        kinds.find(|kind| kind.is(name))
    };
    // Read on every extraction round, and few objects have any.
    let objects: Vec<&O> =
        par.iter(objects).filter(|object| object.directives().any(|(name, _)| kind(name).is_some())).collect();
    let mut settings = ImageSettings::default();
    for object in objects {
        for (name, value) in object.directives() {
            let Some(kind) = kind(name) else {
                continue;
            };
            let value = std::str::from_utf8(value.unwrap_or_default())
                .with_context(|| format!("{}: directive is not UTF-8", object.name))?;
            let context = || format!("/{}:{value} in {}", String::from_utf8_lossy(name), object.name);
            match kind {
                Directive::Entry => {
                    ensure!(!value.is_empty(), "{}: missing entry point symbol name", object.name);
                    settings.entry = Some(value.to_owned());
                }
                Directive::Subsystem => {
                    let (name, version) = bald_args_pe_values::subsystem(value).with_context(context)?;
                    settings.subsystem = Some(name);
                    if version.is_some() {
                        settings.subsystem_version = version;
                    }
                }
                Directive::Stack => {
                    let (reserve, commit) = bald_args_pe_values::size_pair(value).with_context(context)?;
                    settings.stack_reserve = Some(reserve);
                    if commit.is_some() {
                        settings.stack_commit = commit;
                    }
                }
                Directive::Include
                | Directive::Export
                | Directive::AlternateName
                | Directive::DefaultLib
                | Directive::NoDefaultLib
                | Directive::FailIfMismatch
                | Directive::ManifestDependency
                | Directive::Section
                | Directive::Merge
                | Directive::DisallowLib
                | Directive::Release
                | Directive::ExcludeSymbols
                | Directive::AlignComm
                | Directive::EditAndContinue
                | Directive::GuardSym
                | Directive::ThrowingNew
                | Directive::InferAsanLibs
                | Directive::Incremental
                | Directive::Heap
                | Directive::Attr
                | Directive::Arm64xSameAddress => settings.release = true,
            }
        }
    }
    Ok(settings)
}

/// Whether any object's directives export a symbol (`-export:`).
pub fn exports_any(objects: &[bald_coff::CoffObject<'_>]) -> bool {
    use bald_coff_directive_option::DirectiveOption;
    objects.iter().any(|object| object.directive_arguments(DirectiveOption::Export).next().is_some())
}

/// Add `-exclude-symbols:a,b` directive names to the auto-export exclusions,
/// as LLD does for MinGW objects.
pub fn excluded_symbols(par: &bald_par::Par, objects: &[bald_coff::CoffObject<'_>], symbols: &mut Vec<String>) {
    use rayon::prelude::*;
    let of = |object: &bald_coff::CoffObject<'_>| {
        let mut symbols: Vec<String> = Vec::new();
        for value in object.directive_values(bald_coff_directive_option::DirectiveOption::ExcludeSymbols) {
            symbols.extend(
                value
                    .split(|&byte| byte == b',')
                    .filter(|name| !name.is_empty())
                    .map(|name| String::from_utf8_lossy(name).into_owned()),
            );
        }
        symbols
    };
    let found: Vec<Vec<String>> = par.iter(objects).map(of).collect();
    symbols.extend(found.into_iter().flatten());
}

pub fn object(machine: u16, directives: &[String]) -> Result<Vec<u8>> {
    object_bytes(machine, directives.iter().map(String::as_bytes))
}

/// Serialize synthetic directive values without decoding symbol identities.
pub fn object_bytes<'a>(machine: u16, directives: impl IntoIterator<Item = &'a [u8]>) -> Result<Vec<u8>> {
    let mut data = Vec::new();
    for mut directive in directives {
        let restored;
        if directive.contains(&0) {
            restored = bald_input_file_name::restore(directive);
            directive = &restored;
            ensure!(!directive.contains(&0), "invalid NUL in PE directive");
        }
        let Some(colon) = directive.iter().position(|&byte| byte == b':') else {
            ensure!(directive.eq_ignore_ascii_case(b"/inferasanlibs"), "directive requires a value");
            data.extend_from_slice(directive);
            data.push(b' ');
            continue;
        };
        let (key, value) = (&directive[..colon], &directive[colon + 1..]);
        ensure!(!key.contains(&b'"'), "invalid quote in PE directive key");
        data.extend_from_slice(key);
        data.extend_from_slice(b":\"");
        if value.contains(&b'"') {
            let mut slashes = 0;
            for &byte in value {
                if byte == b'\\' {
                    slashes += 1;
                    continue;
                }
                data.extend(std::iter::repeat_n(b'\\', if byte == b'"' { 2 * slashes + 1 } else { slashes }));
                data.push(byte);
                slashes = 0;
            }
            data.extend(std::iter::repeat_n(b'\\', 2 * slashes));
        } else {
            let trailing = value.iter().rev().take_while(|&&byte| byte == b'\\').count();
            data.extend_from_slice(value);
            data.extend(std::iter::repeat_n(b'\\', trailing));
        }
        data.extend_from_slice(b"\" ");
    }
    directive_object(machine, &data)
}

/// A COFF object whose only section is the `.drectve` `data`.
fn directive_object(machine: u16, data: &[u8]) -> Result<Vec<u8>> {
    let size = u32::try_from(data.len())?;
    let mut out = vec![0; 60];
    Le::put_at::<u16>(&mut out, 0, machine);
    Le::put_at(&mut out, 2, 1u16);
    Le::put_at::<u32>(&mut out, 8, 60 + size);
    out[20..28].copy_from_slice(b".drectve");
    Le::put_at::<u32>(&mut out, 36, size);
    Le::put_at(&mut out, 40, 60u32);
    Le::put_at::<u32>(&mut out, 56, 0x0010_0a00u32);
    out.extend_from_slice(data);
    // An absolute @feat.00 with bit 0 marks the object, which has no code,
    // as /SAFESEH-compatible, as compilers mark every i386 object.
    Le::put_at(&mut out, 12, 1u32);
    out.extend_from_slice(b"@feat.00");
    out.extend_from_slice(&1u32.to_le_bytes());
    out.extend_from_slice(&(-1i16).to_le_bytes());
    out.extend_from_slice(&[0, 0, 3, 0]);
    out.extend_from_slice(&4u32.to_le_bytes());
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn command_line_directives_round_trip_through_coff() {
        let bytes = object(
            0x8664,
            &[
                "/include:root".into(),
                "/alternatename:old=new".into(),
                "/defaultlib:C:\\Program Files\\a.lib".into(),
                "/defaultlib:dir\\".into(),
                "/include:after".into(),
            ],
        )
        .unwrap();
        let parsed =
            bald_coff::CoffObject::parse(bald_coff_types::SyntheticObject::CommandLine.name(), &bytes).unwrap();
        assert_eq!(
            parsed.directive_values(bald_coff_directive_option::DirectiveOption::Include).collect::<Vec<_>>(),
            [b"root".as_slice(), b"after"]
        );
        assert_eq!(
            parsed.directive_values(bald_coff_directive_option::DirectiveOption::DefaultLib).collect::<Vec<_>>(),
            [b"C:\\Program Files\\a.lib".as_slice(), b"dir\\"]
        );
    }

    #[test]
    fn image_settings_take_the_last_of_each_directive() {
        let data = b" /SUBSYSTEM:WINDOWS,6.2 /STACK:0x300000,0x3000 /ENTRY:a /ENTRY:b \
            -subsystem:console /stack:0x400000 /RELEASE";
        let bytes = directive_object(0x8664, data).unwrap();
        let parsed = bald_coff::CoffObject::parse("pragma.obj", &bytes).unwrap();
        bald_test_support_par::par(|par| {
            validate(par, std::slice::from_ref(&parsed), false, false, &bald_args_diagnostics::Diagnostics::default())
        })
        .unwrap();
        let settings = bald_test_support_par::par(|par| image_settings(par, &[&parsed])).unwrap();
        assert_eq!(
            settings,
            ImageSettings {
                entry: Some("b".into()),
                subsystem: Some(Some(bald_args_pe::Subsystem::CONSOLE)),
                subsystem_version: Some((6, 2)),
                stack_reserve: Some(0x40_0000),
                stack_commit: Some(0x3000),
                heap_reserve: None,
                heap_commit: None,
                release: true,
            }
        );
        assert_eq!(settings.subsystem(Some(bald_args_pe::Subsystem::WINDOWS)), Some(bald_args_pe::Subsystem::CONSOLE));
    }

    #[test]
    fn bare_directive_tokens_are_refused_by_lld_link_only() {
        let bytes = directive_object(0x8664, b"foo.lib /include:x").unwrap();
        let parsed = bald_coff::CoffObject::parse("bare.obj", &bytes).unwrap();
        let objects = std::slice::from_ref(&parsed);
        let error = bald_test_support_par::par(|par| {
            validate(par, objects, false, false, &bald_args_diagnostics::Diagnostics::default())
        })
        .unwrap_err();
        assert_eq!(error.to_string(), "foo.lib is not allowed in .drectve (bare.obj)");
        bald_test_support_par::par(|par| {
            validate(par, objects, true, false, &bald_args_diagnostics::Diagnostics::default())
        })
        .unwrap();
    }

    #[test]
    fn gnu_directive_sizes_narrow_only_for_pe32_output() {
        let settings = ImageSettings {
            stack_reserve: Some(u64::MAX),
            stack_commit: Some(0xffff_ffff_8000_0000),
            heap_reserve: Some(0xffff_ffff_8000_0000),
            heap_commit: Some(u64::MAX),
            ..ImageSettings::default()
        };
        for pe32 in [true, false] {
            let (mut sr, mut sc, mut hr, mut hc) = (0, 0, 0, 0);
            super::override_gnu_sizes(&settings, pe32, (&mut sr, &mut sc), (&mut hr, &mut hc));
            assert_eq!(
                (sr, sc, hr, hc),
                if pe32 {
                    (0xffff_ffff, 0x8000_0000, 0x8000_0000, 0xffff_ffff)
                } else {
                    (u64::MAX, 0xffff_ffff_8000_0000, 0xffff_ffff_8000_0000, u64::MAX)
                }
            );
        }
    }

    #[test]
    fn exclude_symbols_directives_extend_auto_export_exclusions() {
        let bytes = object(0x8664, &["-exclude-symbols:a,b".into()]).unwrap();
        let parsed = bald_coff::CoffObject::parse("rust.o", &bytes).unwrap();
        let objects = [parsed];
        bald_test_support_par::par(|par| {
            validate(par, &objects, false, false, &bald_args_diagnostics::Diagnostics::default())
        })
        .unwrap();
        let mut symbols = vec!["cli".to_owned()];
        bald_test_support_par::par(|par| excluded_symbols(par, &objects, &mut symbols));
        assert_eq!(symbols, ["cli", "a", "b"]);
    }

    #[test]
    fn only_native_link_mode_takes_an_explicit_yes_for_asan_libraries() {
        let allowed = |value: Option<&[u8]>, native_msvc| {
            let option = bald_coff_directive_option::DirectiveOption::InferAsanLibs;
            check_value(option, b"INFERASANLIBS", value, "a.obj", native_msvc).is_ok()
        };
        for native_msvc in [false, true] {
            assert!(allowed(None, native_msvc) && allowed(Some(b"no"), native_msvc));
            assert!(!allowed(Some(b"x"), native_msvc) && !allowed(Some(b""), native_msvc));
            assert_eq!(allowed(Some(b"YES"), native_msvc), native_msvc);
        }
    }
}
