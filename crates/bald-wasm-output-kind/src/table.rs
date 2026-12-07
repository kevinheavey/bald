//! CLI policy for the ABI indirect function table.
use super::Requests as OutputRequests;

/// An imported ABI table has no maximum and is never exported by table flags.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Policy {
    Imported,
    Defined { export: bool, growable: bool },
}

impl Default for Policy {
    fn default() -> Self {
        Self::Defined { export: false, growable: false }
    }
}

impl Policy {
    pub fn imported(self) -> bool {
        self == Self::Imported
    }

    pub fn exported(self, export_all: bool) -> bool {
        matches!(self, Self::Defined { export, .. } if export || export_all)
    }

    pub fn maximum(self, minimum: u64) -> Option<u64> {
        matches!(self, Self::Defined { growable: false, .. }).then_some(minimum)
    }
}

/// The half-open range of slots assigned to functions in an ABI table.
#[derive(Clone, Copy, Debug)]
pub struct Extent {
    base: u64,
    end: u64,
}

impl Extent {
    pub fn new(base: u64, entries: u64, table64: bool) -> Result<Self, &'static str> {
        let end = base.checked_add(entries).ok_or("function table size overflow")?;
        if !table64 && end > u64::from(u32::MAX) {
            return Err("32-bit function table size overflow");
        }
        Ok(Self { base, end })
    }

    pub fn base(self) -> u64 {
        self.base
    }

    pub fn minimum(self) -> u64 {
        self.end
    }

    pub fn relocation(self, offset: u64, kind: u8) -> Option<u64> {
        if offset >= self.end - self.base {
            return None;
        }
        match kind {
            1 | 2 | 18 | 19 => Some(self.base + offset),
            12 | 24 => Some(offset),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Requests {
    pub import: bool,
    pub export: bool,
    pub growable: bool,
}

// LLD checks forced imports during configuration, before --version. An
// explicit import/export conflict in an executable is checked only when linking.
#[derive(Clone, Copy, Debug)]
pub enum Configured {
    Ready(Policy),
    ImportAndExport,
}

impl Configured {
    pub fn for_link(self) -> Result<Policy, &'static str> {
        match self {
            Self::Ready(policy) => Ok(policy),
            Self::ImportAndExport => Err("--import-table and --export-table may not be used together"),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Conflicts {
    pic_export: bool,
    reloc_export: bool,
    reloc_growth: bool,
}

impl Requests {
    pub fn configure(self, output: OutputRequests, cooperative: bool) -> Result<Configured, Conflicts> {
        let pic = output.shared || output.pie;
        let conflicts = Conflicts {
            pic_export: pic && self.export,
            reloc_export: output.relocatable && self.export,
            reloc_growth: output.relocatable && self.growable,
        };
        if conflicts.pic_export || conflicts.reloc_export || conflicts.reloc_growth {
            return Err(conflicts);
        }
        if self.import && self.export {
            return Ok(Configured::ImportAndExport);
        }
        let policy = if self.import || pic || output.relocatable {
            Policy::Imported
        } else {
            Policy::Defined { export: self.export || cooperative, growable: self.growable }
        };
        Ok(Configured::Ready(policy))
    }
}

impl Conflicts {
    pub fn messages(self, limit: usize) -> impl Iterator<Item = &'static str> {
        let limit = if limit == 0 { usize::MAX } else { limit };
        [
            self.pic_export.then_some("-shared/-pie is incompatible with --export-table"),
            self.reloc_export.then_some("--relocatable is incompatible with --export-table"),
            self.reloc_growth.then_some("--relocatable is incompatible with --growable-table"),
        ]
        .into_iter()
        .flatten()
        .enumerate()
        .take(limit.saturating_add(1))
        .map(move |(i, message)| if i == limit { super::ERROR_LIMIT_REACHED } else { message })
    }
}
