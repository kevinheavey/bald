//! WebAssembly memory requests are in bytes. The encoded limits are in pages.
#![forbid(unsafe_code)]
use std::fmt;
use std::num::NonZeroU64;

pub mod args;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum PageSize {
    Byte,
    #[default]
    Standard,
}

impl PageSize {
    pub fn bytes(self) -> u64 {
        match self {
            Self::Byte => 1,
            Self::Standard => 65536,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Maximum {
    #[default]
    Automatic,
    Fixed,
    Bytes(NonZeroU64),
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MemoryConfig {
    pub page: PageSize,
    pub heap: u64,
    pub initial: Option<NonZeroU64>,
    pub maximum: Maximum,
}

/// Validated operands of a Wasm memory type, as used in both the memory and import sections.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemoryType {
    initial: u64,
    growth: Growth,
    page: PageSize,
    memory64: bool,
}

// The Wasm limits encoding requires a maximum for every shared memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Growth {
    Unbounded,
    Bounded(u64),
    Shared(u64),
}

impl Growth {
    fn bounded(pages: u64, shared: bool) -> Self {
        if shared { Self::Shared(pages) } else { Self::Bounded(pages) }
    }
}

impl MemoryType {
    pub fn initial(self) -> u64 {
        self.initial
    }
    pub fn maximum(self) -> Option<u64> {
        match self.growth {
            Growth::Unbounded => None,
            Growth::Bounded(n) | Growth::Shared(n) => Some(n),
        }
    }
    pub fn page(self) -> PageSize {
        self.page
    }
    pub fn memory64(self) -> bool {
        self.memory64
    }
    pub fn shared(self) -> bool {
        matches!(self.growth, Growth::Shared(_))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LimitError {
    HeapAlignment(PageSize),
    HeapTooLarge(u64),
    InitialAlignment(PageSize),
    InitialTooSmall(u64),
    InitialTooLarge(u64),
    MaximumAlignment(PageSize),
    MaximumTooSmall(u64),
    MaximumTooLarge(u64),
    InitialExceedsMaximum,
}

impl fmt::Display for LimitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::HeapAlignment(page) => {
                write!(f, "initial heap must be aligned to the page size ({} bytes)", page.bytes())
            }
            Self::InitialAlignment(page) => {
                write!(f, "initial memory must be aligned to the page size ({} bytes)", page.bytes())
            }
            Self::MaximumAlignment(page) => {
                write!(f, "maximum memory must be aligned to the page size ({} bytes)", page.bytes())
            }
            Self::HeapTooLarge(n) => write!(f, "initial heap too large, cannot be greater than {n}"),
            Self::InitialTooLarge(n) => write!(f, "initial memory too large, cannot be greater than {n}"),
            Self::MaximumTooLarge(n) => write!(f, "maximum memory too large, cannot be greater than {n}"),
            Self::InitialTooSmall(n) => write!(f, "initial memory too small, {n} bytes needed"),
            Self::MaximumTooSmall(n) => write!(f, "maximum memory too small, {n} bytes needed"),
            Self::InitialExceedsMaximum => f.write_str("initial memory exceeds maximum memory"),
        }
    }
}
impl std::error::Error for LimitError {}

/// A rejected layout. Only callers displaying its diagnostics need the complete list.
#[derive(Debug)]
pub struct LimitErrors<'a> {
    config: &'a MemoryConfig,
    heap_base: u64,
    memory64: bool,
    shared: bool,
    pic: bool,
}

impl LimitErrors<'_> {
    #[cold]
    pub fn diagnostics(self) -> Vec<LimitError> {
        // At most two heap, three initial and three maximum diagnostics.
        let mut errors = Vec::with_capacity(8);
        let format = self.config.check_limits(self.heap_base, self.memory64, self.shared, self.pic, |error| {
            errors.push(error);
            Ok(())
        });
        // Report an unencodable descriptor when the CLI fields themselves passed.
        if errors.is_empty()
            && let Err(error) = format
        {
            errors.push(error);
        }
        errors
    }
}

impl MemoryConfig {
    pub fn limits(
        &self,
        heap_base: u64,
        memory64: bool,
        shared: bool,
        pic: bool,
    ) -> Result<MemoryType, LimitErrors<'_>> {
        self.check_limits(heap_base, memory64, shared, pic, Err).map_err(|_| LimitErrors {
            config: self,
            heap_base,
            memory64,
            shared,
            pic,
        })
    }

    fn check_limits(
        self,
        heap_base: u64,
        memory64: bool,
        shared: bool,
        pic: bool,
        mut report: impl FnMut(LimitError) -> Result<(), LimitError>,
    ) -> Result<MemoryType, LimitError> {
        let page = self.page.bytes();
        let cli_bytes = if memory64 { 1u64 << 34 } else { 1u64 << 32 };
        let max_pages = if memory64 { cli_bytes / page } else { (cli_bytes / page).min(u64::from(u32::MAX)) };
        if !self.heap.is_multiple_of(page) {
            report(LimitError::HeapAlignment(self.page))?;
        }
        let max_heap = cli_bytes.saturating_sub(heap_base);
        if self.heap > max_heap {
            report(LimitError::HeapTooLarge(max_heap))?;
        }
        // LLD continues checking the next field with its unsigned layout cursor
        // even after an oversized heap. Overflow here already implies a heap error.
        let needed = heap_base.wrapping_add(self.heap);
        let initial_bytes = if let Some(n) = self.initial {
            let bytes = n.get();
            if !bytes.is_multiple_of(page) {
                report(LimitError::InitialAlignment(self.page))?;
            }
            if bytes < needed {
                report(LimitError::InitialTooSmall(needed))?;
            }
            if bytes > cli_bytes {
                report(LimitError::InitialTooLarge(cli_bytes))?;
            }
            bytes
        } else {
            needed
        };
        let initial = initial_bytes.div_ceil(page);
        // Layout alone may request more than the CLI cap, up to the format limit.
        let encodable = match (memory64, self.page) {
            (true, PageSize::Byte) => u64::MAX,
            (true, PageSize::Standard) => 1u64 << 48,
            (false, _) => max_pages,
        };
        let growth = match self.maximum {
            Maximum::Bytes(n) => {
                let bytes = n.get();
                if !bytes.is_multiple_of(page) {
                    report(LimitError::MaximumAlignment(self.page))?;
                }
                let needed = initial.wrapping_mul(page);
                if bytes < needed {
                    report(LimitError::MaximumTooSmall(needed))?;
                }
                if bytes > cli_bytes {
                    report(LimitError::MaximumTooLarge(cli_bytes))?;
                }
                Growth::bounded(bytes / page, shared)
            }
            // LLD leaves a zero-page memory growable even with --no-growable-memory.
            Maximum::Fixed if initial != 0 => Growth::bounded(initial, shared),
            Maximum::Automatic | Maximum::Fixed if shared => {
                let limit = if pic { max_pages } else { initial };
                Growth::Shared(limit)
            }
            Maximum::Automatic | Maximum::Fixed => Growth::Unbounded,
        };
        if initial > encodable {
            return Err(LimitError::InitialTooLarge(encodable.saturating_mul(page)));
        }
        if let Maximum::Bytes(n) = self.maximum
            && n.get() / page > encodable
        {
            return Err(LimitError::MaximumTooLarge(encodable.saturating_mul(page)));
        }
        if let Growth::Bounded(limit) | Growth::Shared(limit) = growth
            && limit < initial
        {
            return Err(match self.maximum {
                Maximum::Bytes(_) => LimitError::MaximumTooSmall(initial.saturating_mul(page)),
                Maximum::Automatic | Maximum::Fixed => LimitError::InitialExceedsMaximum,
            });
        }
        Ok(MemoryType { initial, growth, page: self.page, memory64 })
    }
}

#[cfg(kani)]
mod proofs;
