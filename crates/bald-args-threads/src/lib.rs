//! Linker worker selection and LLD's implicit ThinLTO job operand.
use bald_args_spelling::numbers::llvm_unsigned;

#[derive(Clone, Copy)]
pub enum Grammar {
    BaseZero,
    Decimal,
    ElfLld,
}

impl Grammar {
    pub fn select(lld: bool, llvm: bool) -> Self {
        if lld {
            Self::ElfLld
        } else if llvm {
            Self::Decimal
        } else {
            Self::BaseZero
        }
    }
}

/// A thread setting after the driver has classified the spelling.
pub enum Request<'a> {
    Automatic,
    Single,
    Count(&'a str),
}

impl<'a> Request<'a> {
    /// LLVM's required separate count has already been handled by the
    /// operand parser. GNU accepts a bare switch or a numeric lookahead,
    /// including with gold or GNU ld syntax and LLD ELF semantics.
    #[inline]
    pub fn remaining<'arg: 'a, I: Iterator<Item = &'arg str>>(
        arg: &'a str,
        argv: &mut bald_args_spelling::ArgumentCursor<'arg, I>,
    ) -> Option<Self> {
        Some(match arg {
            "--no-threads" => Self::Single,
            "--threads" => match argv.next_if_map(bald_args_spelling::scan::thread_count_operand) {
                Some(word) => Self::Count(word),
                None => Self::Automatic,
            },
            _ => Self::Count(arg.strip_prefix("--threads=")?),
        })
    }
}

#[derive(Default)]
pub struct Threads(Selection);

#[derive(Default)]
enum Selection {
    #[default]
    Automatic,
    Count(usize),
    InvalidFallback {
        workers: usize,
        spelling: Box<str>,
    },
}

impl Threads {
    pub fn count(workers: usize) -> Self {
        Self(Selection::Count(workers))
    }

    pub fn parse<const MAX: usize>(value: &str, grammar: Grammar) -> Option<Self> {
        let radix = if matches!(grammar, Grammar::Decimal) { 10 } else { 0 };
        let workers = usize::try_from(llvm_unsigned(value, radix)?).ok()?;
        if !(1..=MAX).contains(&workers) {
            return None;
        }
        if matches!(grammar, Grammar::ElfLld) && llvm_unsigned(value, 10).and_then(|n| u32::try_from(n).ok()).is_none()
        {
            return Some(Self(Selection::InvalidFallback { workers, spelling: value.into() }));
        }
        Some(Self::count(workers))
    }

    /// Commit a setting only after validation. For diagnostics return
    /// the original, unmodified count on failure.
    pub fn apply<'a, const MAX: usize>(&mut self, request: Request<'a>, grammar: Grammar) -> Result<(), &'a str> {
        *self = match request {
            Request::Automatic => Self::default(),
            Request::Single => Self::count(1),
            Request::Count(value) => Self::parse::<MAX>(value, grammar).ok_or(value)?,
        };
        Ok(())
    }

    pub fn workers(&self) -> Option<usize> {
        match self.0 {
            Selection::Automatic => None,
            Selection::Count(n) | Selection::InvalidFallback { workers: n, .. } => Some(n),
        }
    }

    pub fn thinlto_error(&self, explicit_jobs: impl FnOnce() -> bool) -> Option<&str> {
        match &self.0 {
            Selection::InvalidFallback { spelling, .. } if !explicit_jobs() => Some(spelling),
            Selection::Automatic | Selection::Count(_) | Selection::InvalidFallback { .. } => None,
        }
    }
}
