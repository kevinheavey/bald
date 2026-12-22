//! Archive group numbering, lazy input selection and deferred ELF LLD diagnostics.

#[derive(Clone, Copy)]
pub enum Bracket {
    StartGroup,
    EndGroup,
    StartLib,
    EndLib,
}

#[derive(Clone, Copy, Default)]
enum Position {
    #[default]
    Outside,
    Group,
    LibraryGroup,
    UngroupedLibrary,
}

impl Position {
    fn grouped(self) -> bool {
        matches!(self, Self::Group | Self::LibraryGroup)
    }

    fn lazy(self) -> bool {
        matches!(self, Self::LibraryGroup | Self::UngroupedLibrary)
    }
}

#[derive(Clone, Copy)]
enum Error {
    NestedGroup,
    StrayEndGroup,
    NestedLib,
    LibInGroup,
    StrayEndLib,
}

#[derive(Default)]
pub struct LldBrackets {
    position: Position,
    first_error: Option<Error>,
    /// Between --start-lib and --end-lib, whatever the groups.
    lib_open: bool,
    /// The first misnested --start-lib or --end-lib, which gold also
    /// refuses with its groups nesting freely.
    lib_error: Option<Error>,
}

impl LldBrackets {
    pub fn advance(&mut self, event: Bracket) {
        use Bracket::{EndGroup, EndLib, StartGroup, StartLib};
        use Position::{Group, LibraryGroup, Outside, UngroupedLibrary};
        let previous = self.position;
        if self.first_error.is_none() {
            self.first_error = match event {
                StartGroup if previous.grouped() => Some(Error::NestedGroup),
                EndGroup if !previous.grouped() => Some(Error::StrayEndGroup),
                StartLib if previous.lazy() => Some(Error::NestedLib),
                StartLib if previous.grouped() => Some(Error::LibInGroup),
                EndLib if !previous.lazy() => Some(Error::StrayEndLib),
                StartGroup | EndGroup | StartLib | EndLib => None,
            };
        }
        match event {
            StartLib if self.lib_open => self.lib_error = self.lib_error.or(Some(Error::NestedLib)),
            EndLib if !self.lib_open => self.lib_error = self.lib_error.or(Some(Error::StrayEndLib)),
            StartLib | EndLib => self.lib_open = matches!(event, StartLib),
            StartGroup | EndGroup => {}
        }
        // LLD continues scanning after an error and still stamps later operands.
        self.position = match event {
            StartLib => LibraryGroup,
            EndLib => Outside,
            StartGroup if previous.lazy() => LibraryGroup,
            StartGroup => Group,
            EndGroup if previous.lazy() => UngroupedLibrary,
            EndGroup => Outside,
        };
    }

    pub fn error(&self) -> Option<&'static str> {
        self.first_error.map(Error::message)
    }

    /// A misnested --start-lib or --end-lib alone, as gold reports it.
    pub fn lib_error(&self) -> Option<&'static str> {
        self.lib_error.map(Error::message)
    }
}

impl Error {
    fn message(self) -> &'static str {
        match self {
            Error::NestedGroup => "nested --start-group",
            Error::StrayEndGroup => "stray --end-group",
            Error::NestedLib => "nested --start-lib",
            Error::LibInGroup => "may not nest --start-lib in --start-group",
            Error::StrayEndLib => "stray --end-lib",
        }
    }
}

enum Grouping {
    Gnu { depth: u32 },
    Lld,
}

// Only the outside transition can borrow the ordinal for allocation. An
// in-group --start-lib can still change laziness via LldBrackets.
mod scan {
    #[derive(Default)]
    #[cfg_attr(kani, derive(kani::Arbitrary))]
    pub(super) struct Ordinal(u32);
    pub(super) struct Outside<'a>(&'a mut Ordinal);

    impl Ordinal {
        pub(super) fn get(&self) -> u32 {
            self.0
        }
    }
    impl super::InputGroups {
        pub(super) fn outside(&mut self) -> Option<Outside<'_>> {
            if self.grouped() { None } else { Some(Outside(&mut self.ordinal)) }
        }
    }
    impl Outside<'_> {
        pub(super) fn allocate(self) -> Result<(), &'static str> {
            let ordinal = &mut self.0.0;
            *ordinal = ordinal.checked_add(1).ok_or("too many archive groups")?;
            Ok(())
        }
    }
}

pub struct InputGroups {
    grouping: Grouping,
    ordinal: scan::Ordinal,
    lld: LldBrackets,
    // COFF /start-lib and /end-lib select lazy operands independently of ELF brackets.
    coff_lazy: Option<bool>,
}

impl Default for InputGroups {
    fn default() -> Self {
        Self::new(false)
    }
}

impl InputGroups {
    pub fn new(lld: bool) -> Self {
        Self {
            grouping: if lld { Grouping::Lld } else { Grouping::Gnu { depth: 0 } },
            ordinal: scan::Ordinal::default(),
            lld: LldBrackets::default(),
            coff_lazy: None,
        }
    }

    pub fn advance(&mut self, event: Bracket) -> Result<(), &'static str> {
        use Bracket::{EndGroup, EndLib, StartGroup, StartLib};
        if matches!(event, StartGroup | StartLib)
            && let Some(outside) = self.outside()
        {
            outside.allocate()?;
        }
        if let Grouping::Gnu { depth } = &mut self.grouping {
            match event {
                StartGroup => {
                    *depth = depth.checked_add(1).ok_or("archive groups nested too deeply")?;
                }
                EndGroup if *depth == 0 => {
                    self.lld.advance(event);
                    return Err("group ended before it began");
                }
                EndGroup => *depth -= 1,
                StartLib | EndLib => {}
            }
        }
        self.lld.advance(event);
        if matches!(event, StartLib | EndLib) {
            self.coff_lazy = None;
        }
        Ok(())
    }

    pub fn set_coff_lazy<const LAZY: bool>(&mut self) {
        self.coff_lazy = Some(LAZY);
    }

    pub fn lazy(&self) -> bool {
        self.coff_lazy.unwrap_or(self.lld.position.lazy())
    }

    fn grouped(&self) -> bool {
        match self.grouping {
            Grouping::Gnu { depth } => depth != 0,
            Grouping::Lld => self.lld.position.grouped(),
        }
    }

    pub fn group(&self) -> u32 {
        if self.grouped() { self.ordinal.get() } else { 0 }
    }

    pub fn operand_group(&self) -> u32 {
        if matches!(self.grouping, Grouping::Gnu { .. }) && self.lazy() { self.ordinal.get() } else { self.group() }
    }

    /// GNU groups still open at the end of the command line, which GNU ld
    /// closes there with a warning each.
    pub fn gnu_unclosed(&self) -> u32 {
        match self.grouping {
            Grouping::Gnu { depth } => depth,
            Grouping::Lld => 0,
        }
    }

    pub fn lld_error(&self) -> Option<&'static str> {
        self.lld.error()
    }

    /// A misnested --start-lib or --end-lib, which GNU-mode links refuse
    /// as gold does while their groups nest freely.
    pub fn lib_error(&self) -> Option<&'static str> {
        self.lld.lib_error()
    }
}

#[cfg(kani)]
mod arbitrary;
