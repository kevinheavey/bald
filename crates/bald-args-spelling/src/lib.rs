pub mod link_mode;
pub mod numbers;
pub mod program;
pub mod scan;
pub mod wasm;

include!(concat!(env!("OUT_DIR"), "/long_options.rs"));
include!(concat!(env!("OUT_DIR"), "/driver_options.rs"));

/// Switch to the spelling expected by the handler, retaining any attached value.
pub fn canonical_option(arg: &str, lld: bool) -> Option<String> {
    canonical_parts(arg, lld).map(|(prefix, rest)| format!("{prefix}{rest}"))
}

/// Replacement dash prefix and the unmodified suffix, before allocation.
pub fn canonical_parts(arg: &str, lld: bool) -> Option<(&'static str, &str)> {
    /// Arms spelled with ONE dash: fold `--x` down to `-x`.
    fn to_single(name: &str) -> bool {
        matches!(
            name,
            "assert"
                | "Bstatic"
                | "Bdynamic"
                | "Bshareable"
                | "Bsymbolic"
                | "Bsymbolic-functions"
                | "Bno-symbolic"
                | "Bgroup"
                | "dn"
                | "dy"
                | "call_shared"
                | "non_shared"
                | "pie"
                | "no-pie"
                | "nostdlib"
                | "plugin"
                | "shared"
                | "static"
                | "soname"
                | "init"
                | "fini"
                | "rpath"
                | "rpath-link"
                | "export-dynamic"
                | "EL"
                | "EB"
                | "Ttext"
                | "Tdata"
                | "Tbss"
                | "Ttext-segment"
                | "Trodata-segment"
                | "Tldata-segment"
                | "dT"
                | "Qy"
                | "Ur"
                | "qmagic"
                | "flto"
        )
    }
    // The parser catalog covers most double-dash arms. These spellings
    // include GNU PE options outside that catalog and hash-style, whose
    // attached form also has a single-dash arm.
    fn force_double(name: &str) -> bool {
        matches!(
            name,
            "base_file"
                | "compat-implib"
                | "disable-auto-image-base"
                | "disable-auto-import"
                | "disable-long-section-names"
                | "disable-reloc-section"
                | "disable-runtime-pseudo-reloc"
                | "disable-stdcall-fixup"
                | "dll-search-prefix"
                | "enable-auto-image-base"
                | "enable-auto-import"
                | "enable-extra-pe-debug"
                | "enable-extra-pep-debug"
                | "enable-long-section-names"
                | "enable-reloc-section"
                | "enable-runtime-pseudo-reloc"
                | "enable-runtime-pseudo-reloc-v1"
                | "enable-runtime-pseudo-reloc-v2"
                | "enable-stdcall-fixup"
                | "exclude-all-symbols"
                | "exclude-modules-for-implib"
                | "exclude-symbols"
                | "export-all-symbols"
                | "file-alignment"
                | "force-exe-suffix"
                | "hash-style"
                | "heap"
                | "kill-at"
                | "large-address-aware"
                | "major-image-version"
                | "major-os-version"
                | "major-subsystem-version"
                | "minor-image-version"
                | "minor-os-version"
                | "minor-subsystem-version"
                | "no-demangle"
                | "out-implib"
                | "output-def"
                | "section-alignment"
                | "stack"
                | "support-old-code"
                | "warn-duplicate-exports"
        )
    }
    /// Values attached with `=` whose single-dash arm accepts them that way.
    fn attached_single(name: &str) -> bool {
        matches!(
            name,
            "Ttext"
                | "Tdata"
                | "Tbss"
                | "Ttext-segment"
                | "Trodata-segment"
                | "Tldata-segment"
                | "hash-style"
                | "plugin-opt"
                | "flto"
                | "flto-partition"
                | "fuse-ld"
        )
    }
    let rest = arg.strip_prefix('-')?;
    if let Some(body) = rest.strip_prefix('-') {
        return match body.split_once('=') {
            Some((name, _)) => attached_single(name).then_some(("-", body)),
            None => to_single(body).then_some(("-", body)),
        };
    }
    let name = rest.split_once('=').unwrap_or((rest, "")).0;
    // GNU ld reads -eh-frame-hdr as a long option, but -library=b as
    // -l ibrary=b. Keep short clusters and ld64's -demangle distinct.
    if name.len() < 2 {
        return None;
    }
    (force_double(name)
        || parsed_long_option(name)
            && (lld || !short_with_one_dash(name))
            && !to_single(name)
            && !attached_single(name)
            && (lld || !matches!(name, "demangle")))
    .then_some(("--", rest))
}

/// Whether `-name=value` (`one_dash`) or `--name=value` is an option whose
/// arm reads its value as the next word, so the value is split off.
pub fn splits_joined_value(name: &str, one_dash: bool) -> bool {
    /// Value-taking options whose arms read the value from the next argument.
    fn separated_value(name: &str) -> bool {
        matches!(
            name,
            "architecture"
                | "assert"
                | "chroot"
                | "discard-section"
                | "dynamic-linker"
                | "filler"
                | "fini"
                | "gpsize"
                | "init"
                | "library"
                | "library-path"
                | "Map"
                | "mri-script"
                | "no-discard-section"
                | "output"
                | "physical-image-base"
                | "plugin"
                | "section-align"
                | "section-order"
                | "split-stack-adjust-size"
                | "task-link"
                | "version-exports-section"
        )
    }
    separated_value(name) && !(one_dash && short_with_one_dash(name))
}

/// Whether ld reads `-name` with one dash as a short-option cluster rather
/// than the long option `name`: its EXACTLY_TWO_DASHES options, and any
/// `-l...`, which it rewrites to `--library=...` first. `-output=x` is
/// `-o utput=x`.
pub fn short_with_one_dash(name: &str) -> bool {
    fn exactly_two_dashes(name: &str) -> bool {
        matches!(
            name,
            "architecture"
                | "export-dynamic-symbol"
                | "export-dynamic-symbol-list"
                | "format"
                | "mri-script"
                | "no-omagic"
                | "oformat"
                | "omagic"
                | "output"
                | "undefined-version"
        )
    }
    matches!(name.as_bytes(), [b'l', ..]) || exactly_two_dashes(name)
}

/// `--demangle[=style]` or `--no-demangle`, with one dash or two: whether
/// to demangle. ld's styles all name a demangler; only `none` turns it off.
/// A bare `-demangle` is left to ld64's arm, which also demangles.
pub fn demangle_option(arg: &str) -> Option<bool> {
    let name = (arg.strip_prefix("--").or_else(|| arg.strip_prefix('-')))?;
    let on = match name {
        "demangle" => true,
        "no-demangle" => false,
        _ => match name.strip_prefix("demangle=")? {
            "none" => false,
            "auto" | "gnu-v3" | "java" | "gnat" | "dlang" | "rust" => true,
            _ => return None,
        },
    };
    Some(on)
}

/// Present a joined value such as `--output=a.out` to the handler as its next word.
pub type JoinedValues<'a, 'arg, I> = ArgumentCursor<'arg, &'a mut I>;

pub struct ArgumentCursor<'arg, I> {
    rest: I,
    value: Option<&'arg str>,
    lld: bool,
}

impl<'arg, I: Iterator<Item = &'arg str>> ArgumentCursor<'arg, I> {
    pub fn new(rest: I, lld: bool) -> Self {
        Self { rest, value: None, lld }
    }

    /// Consume a claimed operand or leave the exact word for the next handler.
    #[inline(always)]
    pub fn next_if_map<T>(&mut self, claim: impl FnOnce(&'arg str) -> Option<T>) -> Option<T> {
        let word = self.next()?;
        let value = claim(word);
        if value.is_none() {
            self.value = Some(word);
        }
        value
    }

    /// Restore an unread joined operand before retrying the expanded spelling.
    pub fn retry_expanded(&mut self, option: String) -> String {
        match self.value.take() {
            Some(value) => format!("{option}={value}"),
            None => option,
        }
    }

    /// Split an expanded option whose operand still borrows the original argv.
    pub fn split_expanded<'text>(&mut self, arg: &'text str, original: &'arg str) -> &'text str {
        let Some((name, _)) = arg.split_once('=') else { return arg };
        if !splits_joined_value(name.trim_start_matches('-'), false) {
            return arg;
        }
        let Some((_, value)) = original.split_once('=') else { return arg };
        self.value = Some(value);
        name
    }

    /// The option part of a joined `--name=value`, queueing the value as
    /// the next argument; anything else unchanged.
    pub fn split(&mut self, arg: &'arg str) -> &'arg str {
        fn separate(head: &str, lld: bool) -> bool {
            let Some(rest) = head.strip_prefix('-') else { return false };
            match rest.strip_prefix('-') {
                Some(name) => splits_joined_value(name, false),
                None => splits_joined_value(rest, !lld),
            }
        }
        fn treatment(value: &str) -> bool {
            matches!(value, "error" | "dynamic_lookup" | "warning" | "suppress")
        }
        if arg == "-undefined" && !self.lld {
            let Some(value) = self.rest.next() else { return arg };
            self.value = Some(value);
            return if treatment(value) { "--undefined-treatment" } else { "--undefined" };
        }
        let Some((head, value)) = arg.split_once('=') else { return arg };
        if !separate(head, self.lld) {
            return arg;
        }
        self.value = Some(value);
        head
    }
}

impl<'arg, I: Iterator<Item = &'arg str>> Iterator for ArgumentCursor<'arg, I> {
    type Item = &'arg str;

    fn next(&mut self) -> Option<&'arg str> {
        if let Some(value) = self.value.take() { Some(value) } else { self.rest.next() }
    }
}

/// Whether `arg` is an option ld.lld takes and neither GNU ld nor gold
/// does: a command line written for ld.lld (Chrome's, from clang).
pub fn lld_only_option(arg: &str) -> bool {
    let Some(long) = arg.strip_prefix('-') else {
        return false;
    };
    let name = long.split_once('=').map_or(long, |(name, _)| name);
    if let Some(name) = name.strip_prefix('-')
        && ["lto-", "no-lto-", "thinlto-"].iter().any(|prefix| name.starts_with(prefix))
    {
        return true;
    }
    matches!(
        name.trim_start_matches('-'),
        "mllvm"
            | "pack-dyn-relocs"
            | "color-diagnostics"
            | "no-color-diagnostics"
            | "ignore-function-address-equality"
            | "ignore-data-address-equality"
            | "warn-backrefs"
            | "warn-backrefs-exclude"
            | "why-extract"
            | "symbol-ordering-file"
            | "fortran-common"
            | "no-fortran-common"
            | "shuffle-sections"
            | "use-android-relr-tags"
            | "save-temps"
    )
}

/// Split LLVM's auto-sensed integer radix from its digits. Sign validation and
/// numeric width belong to the caller; a leading zero selects octal.
pub fn auto_radix_digits(text: &str) -> (u32, &str) {
    // Each split follows one or two ASCII bytes, hence a UTF-8 boundary.
    match text.as_bytes() {
        [b'0', b'x' | b'X', ..] => (16, text.split_at(2).1),
        [b'0', b'b' | b'B', ..] => (2, text.split_at(2).1),
        [b'0', b'o', ..] => (8, text.split_at(2).1),
        [b'0', _, ..] => (8, text.split_at(1).1),
        _ => (10, text),
    }
}

/// Whether `program` was run as ld.lld (or a versioned `ld.lld-18`), with
/// or without Windows' `.exe`, which lld drops in any case before reading
/// its name. (`file_stem` would leave `ld` of `ld.lld`.)
pub fn names_ld_lld(program: &std::ffi::OsStr) -> bool {
    program::flavor(Some(program)) == Some(program::Flavor::Elf)
}

/// Whether `program` is GNU ld's own name, `ld.bfd` (or a `<target>-ld.bfd`).
pub fn names_ld_bfd(program: &std::ffi::OsStr) -> bool {
    program::name(Some(program))
        .is_some_and(|name| name.eq_ignore_ascii_case("ld.bfd") || program::ends_with_ignore_case(name, "-ld.bfd"))
}

/// All aliases for the COFF and Darwin LLVM drivers expose LLD's version.
pub fn names_lld_link_or_ld64(program: &std::ffi::OsStr) -> bool {
    matches!(program::flavor(Some(program)), Some(program::Flavor::Coff | program::Flavor::Macho))
}

/// GNU-only exact long names remain valid when another port also knows them.
pub fn known_gnu_long_option(arg: &str) -> bool {
    exact_gnu_long_option(arg.trim_start_matches('-').split('=').next().unwrap_or(""))
}

/// getopt takes an exact long option name over any longer one it prefixes,
/// in either of GNU ld's option tables.
fn exact_gnu_long_option(name: &str) -> bool {
    GNU_LONG_OPTIONS.iter().any(|&(start, len, _)| {
        let start = usize::from(start);
        &GNU_OPTION_NAMES[start..start + usize::from(len)] == name
    })
}

/// Resolve only unknown GNU long names; ordinary exact options keep their fast path.
pub fn gnu_abbreviation(arg: &str) -> Result<Option<String>, String> {
    gnu_abbreviation_with(arg, &[])
}

/// Include the selected emulation's long-only options in GNU prefix matching.
pub fn gnu_abbreviation_with<'a>(arg: &str, extras: &'a [&'a str]) -> Result<Option<String>, String> {
    gnu_abbreviation_iter(arg, extras.iter().copied())
}

/// Prefix matching with additional names stored without static string pointers.
pub fn gnu_abbreviation_iter<'a>(
    arg: &str,
    extras: impl Iterator<Item = &'a str> + Clone,
) -> Result<Option<String>, String> {
    gnu_abbreviation_target(arg, extras, EmulationOptions::Unknown)
}

fn emulation_option(name: &str) -> Option<EmulationOptions> {
    match name {
        "relax-gp" | "no-relax-gp" | "check-uleb128" | "no-check-uleb128" => Some(EmulationOptions::Riscv),
        "ld-generated-unwind-info" | "no-ld-generated-unwind-info" => Some(EmulationOptions::X86),
        "fix-cortex-a53-835769"
        | "fix-cortex-a53-843419"
        | "no-apply-dynamic-relocs"
        | "no-enum-size-warning"
        | "no-wchar-size-warning"
        | "pic-veneer"
        | "stub-group-size" => Some(EmulationOptions::Arm),
        _ => None,
    }
}

/// Which emulation's own long options join GNU's prefix table.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EmulationOptions {
    /// The emulation is not known: Arm's options may still apply.
    Unknown,
    Riscv,
    /// armelf.em and aarch64elf.em.
    Arm,
    /// The x86 emulations (elf_x86_64.em, elf_i386.em).
    X86,
    /// An emulation with none of these options.
    Other,
}

/// A spelling from another driver that GNU must expand before dispatch.
pub fn gnu_prefix_collision(arg: &str) -> bool {
    matches!(arg, "-U" | "--U" | "-Q" | "--Q" | "-export" | "--export" | "--dll" | "-dll" | "--map" | "--arch")
        || arg.starts_with("--arch=")
}

/// Emulation-only options participate only in their emulation's prefix table.
pub fn gnu_abbreviation_target<'a>(
    arg: &str,
    extras: impl Iterator<Item = &'a str> + Clone,
    emulation: EmulationOptions,
) -> Result<Option<String>, String> {
    let Some(rest) = arg.strip_prefix("--").or_else(|| arg.strip_prefix('-')) else {
        return Ok(None);
    };
    let (name, value) = rest.split_once('=').map_or((rest, None), |(n, v)| (n, Some(v)));
    let foreign = gnu_prefix_collision(arg);
    if name.is_empty()
        || !foreign && name.len() < 2 && value.is_none()
        || (!foreign && parsed_long_option(name) && !extras.clone().any(|option| option.starts_with(name)))
        || extras.clone().any(|option| option == name)
        || !foreign && parsed_single_option(name)
        || short_with_one_dash(name) && !arg.starts_with("--")
        || exact_gnu_long_option(name)
    {
        return Ok(None);
    }
    let resolve = |second: bool| {
        let mut matches = GNU_LONG_OPTIONS
            .iter()
            .filter_map(|&(start, len, identity)| {
                if (identity & 1 != 0) != second {
                    return None;
                }
                let start = usize::from(start);
                let full = &GNU_OPTION_NAMES[start..start + usize::from(len)];
                (full.starts_with(name)
                    && emulation_option(full).is_none_or(|own| {
                        own == emulation
                            || matches!(own, EmulationOptions::Arm | EmulationOptions::X86)
                                && emulation == EmulationOptions::Unknown
                    }))
                .then_some((full, usize::from(identity)))
            })
            .chain(extras.clone().enumerate().filter_map(|(index, full)| {
                if second || !full.starts_with(name) {
                    return None;
                }
                let identity = GNU_LONG_OPTIONS
                    .iter()
                    .find_map(|&(start, len, identity)| {
                        let start = usize::from(start);
                        (&GNU_OPTION_NAMES[start..start + usize::from(len)] == full).then_some(usize::from(identity))
                    })
                    .unwrap_or(0x10000 + index);
                Some((full, identity))
            }));
        if matches.clone().any(|(full, _)| full == name) {
            return Ok(None);
        }
        let Some((full, identity)) = matches.next() else {
            return Ok(None);
        };
        if full == name {
            return Ok(None);
        }
        // GNU's first pass is getopt_long_only, where glibc calls any second
        // partial match ambiguous, even one naming the same option.
        if matches.any(|(other_full, other)| if second { other != identity } else { other_full != full }) {
            return Err(format!("option `{arg}` is ambiguous"));
        }
        Ok(Some(full))
    };
    let first = resolve(false);
    let full = match first {
        Ok(Some(full)) => Some(full),
        other if arg.starts_with("--") => match resolve(true) {
            Ok(None) => other?,
            result => result?,
        },
        other => other?,
    };
    Ok(full.map(|full| match value {
        Some(v) => format!("--{full}={v}"),
        None => format!("--{full}"),
    }))
}
