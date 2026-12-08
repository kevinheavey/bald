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

impl MemoryConfig {
    pub fn limits(self, heap_base: u64, memory64: bool, shared: bool, pic: bool) -> Result<MemoryType, LimitError> {
        let page = self.page.bytes();
        // LLD caps explicit requests at 16 GiB for memory64. With one-byte
        // pages a memory32 count must also fit in a u32.
        let max_pages = if memory64 { (1u64 << 34) / page } else { ((1u64 << 32) / page).min(u64::from(u32::MAX)) };
        let max_bytes = max_pages * page;
        if !self.heap.is_multiple_of(page) {
            return Err(LimitError::HeapAlignment(self.page));
        }
        let max_heap = max_bytes.saturating_sub(heap_base);
        if self.heap > max_heap {
            return Err(LimitError::HeapTooLarge(max_heap));
        }
        let needed = heap_base + self.heap;
        let initial = if let Some(n) = self.initial {
            let bytes = n.get();
            if !bytes.is_multiple_of(page) {
                return Err(LimitError::InitialAlignment(self.page));
            }
            if bytes < needed {
                return Err(LimitError::InitialTooSmall(needed));
            }
            if bytes > max_bytes {
                return Err(LimitError::InitialTooLarge(max_bytes));
            }
            bytes / page
        } else {
            needed.div_ceil(page)
        };
        // Layout alone may request more than the CLI cap, up to the format limit.
        let encodable = match (memory64, self.page) {
            (true, PageSize::Byte) => u64::MAX,
            (true, PageSize::Standard) => 1u64 << 48,
            (false, _) => max_pages,
        };
        if initial > encodable {
            return Err(LimitError::InitialTooLarge(encodable.saturating_mul(page)));
        }
        let growth = match self.maximum {
            Maximum::Bytes(n) => {
                let bytes = n.get();
                if !bytes.is_multiple_of(page) {
                    return Err(LimitError::MaximumAlignment(self.page));
                }
                let needed = initial.saturating_mul(page);
                if bytes < needed {
                    return Err(LimitError::MaximumTooSmall(needed));
                }
                if bytes > max_bytes {
                    return Err(LimitError::MaximumTooLarge(max_bytes));
                }
                Growth::bounded(bytes / page, shared)
            }
            // LLD leaves a zero-page memory growable even with --no-growable-memory.
            Maximum::Fixed if initial != 0 => Growth::bounded(initial, shared),
            Maximum::Automatic | Maximum::Fixed if shared => {
                let limit = if pic { max_pages } else { initial };
                if limit < initial {
                    return Err(LimitError::InitialExceedsMaximum);
                }
                Growth::Shared(limit)
            }
            Maximum::Automatic | Maximum::Fixed => Growth::Unbounded,
        };
        Ok(MemoryType { initial, growth, page: self.page, memory64 })
    }
}
