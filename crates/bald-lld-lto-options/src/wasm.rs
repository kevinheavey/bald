//! wasm-ld reads the final worker operands at two different driver phases.
use bald_args_spelling::numbers::llvm_unsigned;
use std::num::NonZeroU32;

#[derive(Default)]
pub struct Requests<'a> {
    pub threads: Option<&'a str>,
    pub jobs: Option<&'a str>,
    pub partitions: Option<&'a str>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum ThreadError<'a> {
    Invalid(&'a str),
    AboveLimit(&'a str),
}

/// A missing operand inherits Bald's pool. Explicit zero and empty operands
/// select LLVM's default strategy for the backend that is actually run.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Jobs {
    #[default]
    Inherit,
    BackendDefault,
    All,
    Count(NonZeroU32),
}

impl Jobs {
    pub fn workers(self, inherited: usize, available: impl FnOnce() -> usize) -> usize {
        match self {
            Self::Inherit => inherited,
            Self::BackendDefault => 0,
            Self::All => available(),
            Self::Count(n) => n.get() as usize,
        }
    }
}

/// Configuration accepts zero. Linking requires an explicit partition count to be positive.
#[derive(Clone, Copy, Default)]
pub struct Partitions(Option<u32>);

pub struct Backend {
    pub partitions: Option<NonZeroU32>,
    pub jobs: Jobs,
}

#[derive(Debug)]
pub enum BackendErrors<'a> {
    ZeroPartitions { invalid_jobs: Option<&'a str> },
    InvalidJobs(&'a str),
}

impl<'a> BackendErrors<'a> {
    pub fn zero_partitions(&self) -> bool {
        matches!(self, Self::ZeroPartitions { .. })
    }

    pub fn invalid_jobs(self) -> Option<&'a str> {
        match self {
            Self::ZeroPartitions { invalid_jobs } => invalid_jobs,
            Self::InvalidJobs(text) => Some(text),
        }
    }
}

impl<'a> Requests<'a> {
    #[inline]
    pub fn linker_workers<const LIMIT: usize>(&self) -> Result<Option<usize>, ThreadError<'a>> {
        self.parse_linker_workers(|workers| workers > LIMIT)
    }

    #[inline]
    fn parse_linker_workers(
        &self,
        exceeds_limit: impl FnOnce(usize) -> bool,
    ) -> Result<Option<usize>, ThreadError<'a>> {
        let Some(value) = self.threads else { return Ok(None) };
        let workers = llvm_unsigned(value, 0)
            .and_then(|n| u32::try_from(n).ok())
            .and_then(NonZeroU32::new)
            .ok_or(ThreadError::Invalid(value))?;
        let workers = workers.get() as usize;
        if exceeds_limit(workers) {
            return Err(ThreadError::AboveLimit(value));
        }
        Ok(Some(workers))
    }

    #[inline]
    pub fn partition_count(&self) -> Result<Partitions, &'a str> {
        self.partitions.map(|text| super::partition_count(text).ok_or(text)).transpose().map(Partitions)
    }

    #[inline]
    pub fn backend(&self, partitions: Partitions) -> Result<Backend, BackendErrors<'a>> {
        match (partitions.0, self.thin_jobs()) {
            (Some(0), jobs) => Err(BackendErrors::ZeroPartitions { invalid_jobs: jobs.err() }),
            (_, Err(text)) => Err(BackendErrors::InvalidJobs(text)),
            (n, Ok(jobs)) => Ok(Backend { partitions: n.and_then(NonZeroU32::new), jobs }),
        }
    }

    fn thin_jobs(&self) -> Result<Jobs, &'a str> {
        // --threads supplies the original spelling. ThinLTO reads it in decimal,
        // even when the linker read it in octal or hex.
        let Some(text) = self.jobs.or(self.threads) else { return Ok(Jobs::Inherit) };
        match text {
            "" => Ok(Jobs::BackendDefault),
            "all" => Ok(Jobs::All),
            _ => {
                let n = super::decimal_jobs(text).ok_or(text)?;
                Ok(NonZeroU32::new(n).map_or(Jobs::BackendDefault, Jobs::Count))
            }
        }
    }
}

/// wasm-ld checks `--thinlto-cache-policy` as ld.lld does, LTO or not.
pub fn cache_policy(value: &str) -> anyhow::Result<&str> {
    super::cache_policy::lld_operand(value)
}

#[cfg(kani)]
mod proofs;
