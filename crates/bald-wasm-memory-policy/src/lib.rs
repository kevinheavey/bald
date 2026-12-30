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
    /// The bytes that it has at first. The size of all memory that has 64-bit addresses is 0.
    pub fn bytes(self) -> u64 {
        self.initial.wrapping_mul(self.page.bytes())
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
        let format = self.config.check_limits(self.heap_base, self.memory64, self.shared, self.pic, &mut errors);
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
        match self.check_limits(heap_base, memory64, shared, pic, &mut FirstError) {
            Ok(memory) => Ok(memory),
            Err(_) => Err(LimitErrors { config: self, heap_base, memory64, shared, pic }),
        }
    }

    fn check_limits(
        self,
        heap_base: u64,
        memory64: bool,
        shared: bool,
        pic: bool,
        report: &mut impl Report,
    ) -> Result<MemoryType, LimitError> {
        let bounds = PageBounds::new(self.page, memory64);
        let needed = bounds.check_heap(heap_base, self.heap, report)?;
        let initial = bounds.initial(needed, self.initial, report)?;
        let growth = bounds.growth(initial, self.maximum, shared, pic, report)?;
        bounds.check_format(initial, self.maximum, growth)?;
        Ok(MemoryType { initial, growth, page: self.page, memory64 })
    }
}

// Both paths check fields in the same order. Only diagnostics allocates a list.
trait Report {
    fn emit(&mut self, error: LimitError) -> Result<(), LimitError>;
}

struct FirstError;

impl Report for FirstError {
    fn emit(&mut self, error: LimitError) -> Result<(), LimitError> {
        Err(error)
    }
}

impl Report for Vec<LimitError> {
    fn emit(&mut self, error: LimitError) -> Result<(), LimitError> {
        self.push(error);
        Ok(())
    }
}

#[derive(Clone, Copy)]
struct PageBounds {
    kind: PageSize,
    page: u64,
    cli_bytes: u64,
    max_pages: u64,
    encodable: u64,
}

impl PageBounds {
    fn new(kind: PageSize, memory64: bool) -> Self {
        let page = kind.bytes();
        let cli_bytes = if memory64 { 1u64 << 34 } else { 1u64 << 32 };
        let max_pages = if memory64 { cli_bytes / page } else { (cli_bytes / page).min(u64::from(u32::MAX)) };
        // Layout alone may request more than the CLI cap, up to the format limit.
        let encodable = match (memory64, kind) {
            (true, PageSize::Byte) => u64::MAX,
            (true, PageSize::Standard) => 1u64 << 48,
            (false, _) => max_pages,
        };
        Self { kind, page, cli_bytes, max_pages, encodable }
    }

    fn check_heap(self, heap_base: u64, heap: u64, report: &mut impl Report) -> Result<u64, LimitError> {
        let Self { page, cli_bytes, .. } = self;
        if !heap.is_multiple_of(page) {
            report.emit(LimitError::HeapAlignment(self.kind))?;
        }
        let max_heap = cli_bytes.saturating_sub(heap_base);
        if heap > max_heap {
            report.emit(LimitError::HeapTooLarge(max_heap))?;
        }
        // LLD continues checking the next field with its unsigned layout cursor
        // even after an oversized heap. Overflow here already implies a heap error.
        Ok(heap_base.wrapping_add(heap))
    }

    fn initial(self, needed: u64, requested: Option<NonZeroU64>, report: &mut impl Report) -> Result<u64, LimitError> {
        let Self { page, cli_bytes, .. } = self;
        let initial_bytes = if let Some(n) = requested {
            let bytes = n.get();
            if !bytes.is_multiple_of(page) {
                report.emit(LimitError::InitialAlignment(self.kind))?;
            }
            if bytes < needed {
                report.emit(LimitError::InitialTooSmall(needed))?;
            }
            if bytes > cli_bytes {
                report.emit(LimitError::InitialTooLarge(cli_bytes))?;
            }
            bytes
        } else {
            needed
        };
        Ok(initial_bytes.div_ceil(page))
    }

    fn growth(
        self,
        initial: u64,
        maximum: Maximum,
        shared: bool,
        pic: bool,
        report: &mut impl Report,
    ) -> Result<Growth, LimitError> {
        let Self { page, cli_bytes, max_pages, .. } = self;
        let growth = match maximum {
            Maximum::Bytes(n) => {
                let bytes = n.get();
                if !bytes.is_multiple_of(page) {
                    report.emit(LimitError::MaximumAlignment(self.kind))?;
                }
                let needed = initial.wrapping_mul(page);
                if bytes < needed {
                    report.emit(LimitError::MaximumTooSmall(needed))?;
                }
                if bytes > cli_bytes {
                    report.emit(LimitError::MaximumTooLarge(cli_bytes))?;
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
        Ok(growth)
    }

    fn check_format(self, initial: u64, maximum: Maximum, growth: Growth) -> Result<(), LimitError> {
        let Self { page, encodable, .. } = self;
        if initial > encodable {
            return Err(LimitError::InitialTooLarge(encodable.saturating_mul(page)));
        }
        if let Maximum::Bytes(n) = maximum
            && n.get() / page > encodable
        {
            return Err(LimitError::MaximumTooLarge(encodable.saturating_mul(page)));
        }
        if let Growth::Bounded(limit) | Growth::Shared(limit) = growth
            && limit < initial
        {
            return Err(match maximum {
                Maximum::Bytes(_) => LimitError::MaximumTooSmall(initial.saturating_mul(page)),
                Maximum::Automatic | Maximum::Fixed => LimitError::InitialExceedsMaximum,
            });
        }
        Ok(())
    }
}
