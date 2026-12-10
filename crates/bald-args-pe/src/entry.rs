//! COFF header-entry selection. The winning name is independently a symbol root.

#[derive(Clone, Copy, Default)]
pub enum Request {
    #[default]
    Enabled,
    Omitted,
    NamedAfterOmission,
    MissingName {
        omitted: bool,
    },
}

impl Request {
    /// lld-link validates only the winning /ENTRY operand. /NOENTRY suppresses
    /// the header address but the last named symbol is still a link root.
    pub fn coff_name(&mut self, name: &str) {
        let omitted = !matches!(self, Self::Enabled | Self::MissingName { omitted: false });
        *self = if name.is_empty() {
            Self::MissingName { omitted }
        } else if omitted {
            Self::NamedAfterOmission
        } else {
            Self::Enabled
        };
    }

    pub fn omit(&mut self) {
        *self = match self {
            Self::MissingName { .. } => Self::MissingName { omitted: true },
            Self::Enabled | Self::NamedAfterOmission | Self::Omitted => Self::Omitted,
        };
    }

    /// MinGW translates a winning empty -e to /NOENTRY.
    pub fn mingw_name(&mut self, name: &str) {
        *self = if name.is_empty() { Self::Omitted } else { Self::Enabled };
    }

    pub fn resolve(self, native_msvc: bool) -> Selection {
        match self {
            Self::MissingName { omitted } => Selection::MissingName { omitted },
            Self::Enabled => Selection::Enabled,
            Self::Omitted => Selection::Omitted,
            Self::NamedAfterOmission if native_msvc => Selection::Enabled,
            Self::NamedAfterOmission => Selection::Omitted,
        }
    }
}

/// A missing winning name is diagnosed after opening inputs. Its omission
/// bit still participates in the earlier executable-vs-DLL diagnostic.
#[derive(Clone, Copy, Default)]
pub enum Selection {
    #[default]
    Enabled,
    Omitted,
    MissingName {
        omitted: bool,
    },
}

impl Selection {
    pub fn omitted(self) -> bool {
        matches!(self, Self::Omitted | Self::MissingName { omitted: true })
    }

    pub fn validate_name(self) -> Result<(), &'static str> {
        match self {
            Self::MissingName { .. } => Err("missing entry point symbol name"),
            Self::Enabled | Self::Omitted => Ok(()),
        }
    }
}
