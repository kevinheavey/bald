//! Output flags describe requests until the last --[no-]pie is known.
#![forbid(unsafe_code)]
pub mod memory;
pub mod table;

const ERROR_LIMIT_REACHED: &str = "too many errors emitted, stopping now (use -error-limit=0 to see all errors)";

/// What the link produces. wasm-ld rejects `--shared --pie` and `-r -pie`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OutputKind {
    Executable,
    Pie,
    Shared,
    Relocatable,
    /// `-r --shared`: a relocatable object that keeps PIC code.
    RelocatableShared,
}

impl OutputKind {
    pub fn relocatable(self) -> bool {
        matches!(self, Self::Relocatable | Self::RelocatableShared)
    }

    pub fn shared(self) -> bool {
        matches!(self, Self::Shared | Self::RelocatableShared)
    }

    pub fn pic(self) -> bool {
        self.shared() || self == Self::Pie
    }
}

#[derive(Clone, Copy)]
pub enum Flag {
    Relocatable,
    Shared,
    Pie,
    NoPie,
}

#[derive(Clone, Copy, Default)]
pub struct Requests {
    relocatable: bool,
    shared: bool,
    pie: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Conflict {
    PieWithShared,
    PieWithRelocatable,
    PieWithBoth,
}

impl Requests {
    pub fn apply(&mut self, flag: Flag) {
        match flag {
            Flag::Relocatable => self.relocatable = true,
            Flag::Shared => self.shared = true,
            Flag::Pie => self.pie = true,
            Flag::NoPie => self.pie = false,
        }
    }

    // Format detection must find the input libraries before reporting CLI errors.
    pub fn prefer_shared_libraries(self) -> bool {
        self.shared || self.pie
    }

    pub fn resolve(self) -> Result<OutputKind, Conflict> {
        match (self.relocatable, self.shared, self.pie) {
            (false, false, false) => Ok(OutputKind::Executable),
            (false, false, true) => Ok(OutputKind::Pie),
            (false, true, false) => Ok(OutputKind::Shared),
            (true, false, false) => Ok(OutputKind::Relocatable),
            (true, true, false) => Ok(OutputKind::RelocatableShared),
            (false, true, true) => Err(Conflict::PieWithShared),
            (true, false, true) => Err(Conflict::PieWithRelocatable),
            (true, true, true) => Err(Conflict::PieWithBoth),
        }
    }
}

#[derive(Debug)]
pub struct InterfaceConflicts {
    table: Option<table::Conflicts>,
    memory_export: bool,
}

impl Requests {
    pub fn interfaces<'a>(
        self,
        memory: memory::Requests<'a>,
        table: table::Requests,
        cooperative: bool,
    ) -> Result<(memory::Interface<&'a str>, table::Configured), InterfaceConflicts> {
        match (memory.resolve(self), table.configure(self, cooperative)) {
            (Some(memory), Ok(table)) => Ok((memory, table)),
            (memory, table) => Err(InterfaceConflicts { table: table.err(), memory_export: memory.is_none() }),
        }
    }
}

impl InterfaceConflicts {
    pub fn messages(self, limit: usize) -> impl Iterator<Item = &'static str> {
        let limit = if limit == 0 { usize::MAX } else { limit };
        let [pic_export, reloc_export, reloc_growth] = self.table.map_or([None; 3], table::Conflicts::messages);
        let memory_export = self.memory_export.then_some("--export-memory is incompatible with --shared");
        [pic_export, reloc_export, reloc_growth, memory_export]
            .into_iter()
            .flatten()
            .enumerate()
            .take(limit.saturating_add(1))
            .map(move |(i, message)| if i == limit { ERROR_LIMIT_REACHED } else { message })
    }
}

impl Conflict {
    #[cold]
    pub fn messages(self, limit: usize) -> (&'static str, Option<&'static str>) {
        const SHARED: &str = "-shared and -pie may not be used together";
        const RELOCATABLE: &str = "-r and -pie may not be used together";
        match self {
            Self::PieWithShared => (SHARED, None),
            Self::PieWithRelocatable => (RELOCATABLE, None),
            Self::PieWithBoth => {
                let second = if limit == 1 { ERROR_LIMIT_REACHED } else { RELOCATABLE };
                (SHARED, Some(second))
            }
        }
    }
}

#[cfg(kani)]
mod proofs;
