//! GNU operand counts for the rare invocation-level control scans.

/// A parsed one-dash long alias, rather than a joined GNU short operand.
pub fn parsed_long_alias(arg: &str) -> bool {
    let Some(name) = arg.strip_prefix('-') else { return false };
    !name.starts_with('-') && super::parsed_long_option(name) && !super::short_with_one_dash(name)
}

/// A joined GNU emulation selector, excluding long options such as -mllvm.
pub fn joined_emulation(arg: &str) -> Option<&str> {
    let [b'-', b'm', ..] = arg.as_bytes() else { return None };
    (!reserved_m_option(arg)).then_some(arg.split_at(2).1)
}

/// The option name up to its first joined value delimiter.
pub fn before_equals(name: &str) -> &str {
    match name.as_bytes().iter().position(|&byte| byte == b'=') {
        Some(at) => name.split_at(at).0,
        None => name,
    }
}

fn reserved_m_option(arg: &str) -> bool {
    let name = before_equals(arg.split_at(1).1);
    super::m_single_or_prefix(name) || super::m_long(name) && !super::short_with_one_dash(name)
}

/// CPU switches skipped by binutils 2.44's get_emulation before option parsing.
pub fn gnu_cpu_hint(word: &str) -> bool {
    matches!(word, "-m486" | "-mips1" | "-mips2" | "-mips3" | "-mips4" | "-mips5")
        || matches!(word, "-mips32" | "-mips32r2" | "-mips32r3" | "-mips32r5" | "-mips32r6")
        || matches!(word, "-mips64" | "-mips64r2" | "-mips64r3" | "-mips64r5" | "-mips64r6")
}

/// Claim numeric-looking GNU thread counts, including invalid counts that need a diagnostic.
#[inline]
pub fn thread_count_operand(word: &str) -> Option<&str> {
    let (radix, digits) = super::auto_radix_digits(word);
    (!digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit() || radix == 16 && b.is_ascii_hexdigit()))
        .then_some(word)
}

/// GNU -G owns a digit-leading word even when its numeric value is invalid.
#[inline]
pub fn g_operand(word: &str) -> Option<&str> {
    word.as_bytes().first()?.is_ascii_digit().then_some(word)
}

/// GNU short switches that can take a value attached to their letter.
pub fn gnu_short_takes_value(letter: u8) -> bool {
    b"aAbcefFGhIlLmOoPRTuYyz".contains(&letter)
}

/// Return the operand-free name of an unambiguous GNU abbreviation.
pub fn gnu_expansion(arg: &str) -> Option<&'static str> {
    super::gnu_name(arg, std::iter::empty(), super::EmulationOptions::Unknown).ok().flatten()
}

/// Expand a bare option and report its GNU operand count. A driver
/// that supplies extra names can override this count for its own rows.
pub fn expanded_arity<'a>(arg: &str, extras: impl Iterator<Item = &'a str> + Clone) -> Option<(&'a str, usize)> {
    let name = super::gnu_name(arg, extras, super::EmulationOptions::Unknown).ok()??;
    Some((name, usize::from(super::gnu_required_option(name))))
}

/// A separate operand, or no separate operand, for a known GNU spelling.
/// Joined values have already supplied their operand. Optional values are
/// joined, except Bald's numeric `--threads` and Solaris `-G` handling.
pub fn gnu_operands(arg: &str) -> Option<usize> {
    let single = arg.strip_prefix('-')?;
    let rest = single.strip_prefix('-').unwrap_or(single);
    let name = before_equals(rest);
    if super::exact_gnu_long_option(name) && (arg.starts_with("--") || !super::short_with_one_dash(name)) {
        return Some(usize::from(!rest.contains('=') && super::gnu_required_option(name)));
    }
    if let Some(full) = gnu_expansion(arg) {
        return Some(usize::from(!rest.contains('=') && super::gnu_required_option(full)));
    }
    if arg.starts_with("--") {
        return None;
    }
    let short = *rest.as_bytes().first()?;
    if gnu_short_takes_value(short) {
        return Some(usize::from(rest.len() == 1));
    }
    rest.bytes().all(|byte| b"dEgiMnNqrsStvVxX()".contains(&byte)).then_some(0)
}

/// Shared startup options are recognized before driver-specific table
/// lookup. Native and GNU modes have two optional numeric operands.
pub enum CommonOperand {
    Flag,
    Required,
    Threads,
    G,
}

impl CommonOperand {
    #[inline]
    pub fn parse(arg: &str, numeric: bool) -> Option<Self> {
        match arg {
            "--no-fork"
            | "-no-fork"
            | "--fork"
            | "-fork"
            | "--incremental"
            | "--no-incremental"
            | "--incremental-full"
            | "--incremental-record"
            | "--stats"
            | "-stats"
            | "--perf"
            | "-perf"
            | "--detach"
            | "-detach"
            | "--no-detach"
            | "-no-detach"
            | "--quick-exit"
            | "-quick-exit"
            | "--no-quick-exit"
            | "-no-quick-exit"
            | "--no-threads"
            | "--mmap-output-file"
            | "--no-mmap-output-file"
            | "--lto-worker"
            | "--help-all"
            | "--help-hidden" => Some(Self::Flag),
            "--threads" | "-threads" if numeric => Some(Self::Threads),
            "-G" if numeric => Some(Self::G),
            "--cache"
            | "--chroot"
            | "-chroot"
            | "--lto-adapter"
            | "--lto-library"
            | "--rsp-quoting"
            | "-rsp-quoting"
            | "--threads"
            | "--dependency-file"
            | "--reproduce"
            | "--filler"
            | "--discard-section"
            | "--no-discard-section"
            | "--physical-image-base"
            | "--section-align"
            | "--section-order"
            | "--print-symbol-counts"
            | "--flavor"
            | "-flavor" => Some(Self::Required),
            _ => None,
        }
    }

    #[inline]
    pub fn count(self, next: Option<&str>) -> usize {
        match self {
            Self::Flag => 0,
            Self::Required => 1,
            Self::Threads => usize::from(matches!(next, Some(word) if thread_count_operand(word).is_some())),
            Self::G => usize::from(matches!(next, Some(word) if g_operand(word).is_some())),
        }
    }
}

/// An explicit response quoting request. lld-link accepts only a joined
/// value with the double-dash spelling.
pub enum ResponseQuoting {
    Separate,
    Joined(bool),
}

impl ResponseQuoting {
    #[inline]
    pub fn parse(arg: &str, coff: bool) -> Option<Self> {
        match arg {
            "--rsp-quoting=posix" => Some(Self::Joined(false)),
            "--rsp-quoting=windows" => Some(Self::Joined(true)),
            _ if coff => None,
            "-rsp-quoting=posix" => Some(Self::Joined(false)),
            "-rsp-quoting=windows" => Some(Self::Joined(true)),
            "--rsp-quoting" | "-rsp-quoting" => Some(Self::Separate),
            _ => None,
        }
    }

    /// An invalid or missing value leaves the previous request in force
    /// during response expansion.
    #[inline]
    pub fn update(self, previous: Option<bool>, next: Option<&str>) -> Option<bool> {
        match self {
            Self::Joined(windows) => Some(windows),
            Self::Separate => match next {
                Some("posix") => Some(false),
                Some("windows") => Some(true),
                _ => previous,
            },
        }
    }
}
