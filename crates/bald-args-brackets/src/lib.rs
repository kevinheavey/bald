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
        Some(match self.first_error? {
            Error::NestedGroup => "nested --start-group",
            Error::StrayEndGroup => "stray --end-group",
            Error::NestedLib => "nested --start-lib",
            Error::LibInGroup => "may not nest --start-lib in --start-group",
            Error::StrayEndLib => "stray --end-lib",
        })
    }
}

enum Grouping {
    Gnu { depth: u32 },
    Lld,
}

pub struct InputGroups {
    grouping: Grouping,
    ordinal: u32,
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
            ordinal: 0,
            lld: LldBrackets::default(),
            coff_lazy: None,
        }
    }

    pub fn advance(&mut self, event: Bracket) -> Result<(), &'static str> {
        use Bracket::{EndGroup, EndLib, StartGroup, StartLib};
        match &mut self.grouping {
            Grouping::Lld if !self.lld.position.grouped() && matches!(event, StartGroup | StartLib) => {
                self.ordinal = self.ordinal.checked_add(1).ok_or("too many archive groups")?;
            }
            Grouping::Gnu { depth } => match event {
                StartLib => self.ordinal = self.ordinal.checked_add(1).ok_or("too many archive groups")?,
                StartGroup => {
                    if *depth == 0 {
                        self.ordinal = self.ordinal.checked_add(1).ok_or("too many archive groups")?;
                    }
                    *depth = depth.checked_add(1).ok_or("archive groups nested too deeply")?;
                }
                EndGroup if *depth == 0 => {
                    self.lld.advance(event);
                    return Err("group ended before it began");
                }
                EndGroup => *depth -= 1,
                EndLib => {}
            },
            Grouping::Lld => {}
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

    pub fn group(&self) -> u32 {
        let grouped = match self.grouping {
            Grouping::Gnu { depth } => depth != 0,
            Grouping::Lld => self.lld.position.grouped(),
        };
        if grouped { self.ordinal } else { 0 }
    }

    pub fn operand_group(&self) -> u32 {
        if matches!(self.grouping, Grouping::Gnu { .. }) && self.lazy() { self.ordinal } else { self.group() }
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
}

#[cfg(kani)]
mod proofs;
