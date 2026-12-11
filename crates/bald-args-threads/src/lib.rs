//! Linker worker selection and LLD's implicit ThinLTO job operand.
use bald_args_spelling::numbers::llvm_unsigned;

#[derive(Clone, Copy)]
pub enum Grammar {
    BaseZero,
    Decimal,
    ElfLld,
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
