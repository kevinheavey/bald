//! A PE link's warnings. Most are only text to print; the few a relink
//! decides from keep their parts, so no caller reads them back from text.
use bald_cache_codec::{Cursor, write_blob};
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Warning {
    /// lld-link's LNK4217: `file` imports `symbol`, which `definer` defines.
    LocalImport {
        file: String,
        symbol: String,
        definer: String,
        /// `symbol` as the link's messages spell it.
        shown: String,
    },
    /// `/FORCE`'s report of an undefined `symbol`. `text` lists only the
    /// first references; `users` names every object that has one, each
    /// followed by a line break.
    Undefined {
        symbol: String,
        users: String,
        text: String,
    },
    /// A weak definition of `symbol` in `file` duplicates an earlier one.
    DuplicateWeak {
        symbol: String,
        file: String,
    },
    /// LNK4099: the debug information of `module` cannot be used.
    MissingDebug {
        module: String,
        why: String,
    },
    /// A load-configuration directory that lacks what an option needs.
    LoadConfig(LoadConfig),
    /// GNU ld's report of a `.drectve` option in `file`, which `text` does
    /// not name.
    Directive {
        file: String,
        text: String,
    },
    Other(String),
}

/// What the image's `_load_config_used` lacks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoadConfig {
    /// Control Flow Guard is enabled without one.
    MissingGuardConfig,
    /// `/dependentloadflag` is given without one.
    MissingLoadConfig,
    /// It is too small for `DependentLoadFlags`.
    NoDependentLoadFlags,
    /// It is too small for the guard field it names.
    NoGuardField(GuardField),
}

/// The load-configuration guard fields, in the order the structure has them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuardField {
    Flags,
    LongJumpTargetCount,
    EhContinuationCount,
}

impl GuardField {
    pub const ALL: [GuardField; 3] = [Self::Flags, Self::LongJumpTargetCount, Self::EhContinuationCount];
    const fn name(self) -> &'static str {
        match self {
            Self::Flags => "GuardFlags",
            Self::LongJumpTargetCount => "GuardLongJumpTargetCount",
            Self::EhContinuationCount => "GuardEHContinuationCount",
        }
    }
}

impl fmt::Display for LoadConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingGuardConfig => f.write_str("Control Flow Guard is enabled but '_load_config_used' is missing"),
            Self::MissingLoadConfig => {
                f.write_str("_load_config_used not found, /dependentloadflag will have no effect")
            }
            Self::NoDependentLoadFlags => {
                f.write_str("'_load_config_used' structure too small to include DependentLoadFlags")
            }
            Self::NoGuardField(field) => {
                write!(f, "'_load_config_used' structure too small to include {}", field.name())
            }
        }
    }
}

impl fmt::Display for Warning {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Undefined { text, .. } => f.write_str(text),
            Self::LocalImport { file, definer, shown, .. } => {
                write!(f, "{file}: locally defined symbol imported: {shown} (defined in {definer}) [LNK4217]")
            }
            Self::DuplicateWeak { symbol, file } => write!(f, "duplicate symbol: {symbol}\n>>> defined at {file}"),
            Self::MissingDebug { module, why } => write!(f, "cannot use debug info for `{module}` [LNK4099]: {why}"),
            Self::LoadConfig(missing) => missing.fmt(f),
            Self::Directive { text, .. } | Self::Other(text) => f.write_str(text),
        }
    }
}

impl From<String> for Warning {
    fn from(text: String) -> Self {
        Self::Other(text)
    }
}

impl From<&str> for Warning {
    fn from(text: &str) -> Self {
        Self::Other(text.into())
    }
}

impl From<LoadConfig> for Warning {
    fn from(missing: LoadConfig) -> Self {
        Self::LoadConfig(missing)
    }
}

impl Warning {
    /// Whether the warning's text names `name`.
    pub fn mentions(&self, name: &str) -> bool {
        match self {
            Self::LocalImport { file, symbol, definer, .. } => [file, symbol, definer].iter().any(|s| s.contains(name)),
            Self::Undefined { users, .. } => users.contains(name),
            Self::DuplicateWeak { symbol, file } => symbol.contains(name) || file.contains(name),
            Self::MissingDebug { module, why } => module.contains(name) || why.contains(name),
            Self::LoadConfig(_) => false,
            Self::Directive { file, .. } => file.contains(name),
            Self::Other(text) => text.contains(name),
        }
    }

    /// Append the warning to a cache record.
    pub fn encode(&self, out: &mut Vec<u8>) {
        let parts: (u8, &[&str]) = match self {
            Self::LocalImport { file, symbol, definer, shown } => (1, &[file, symbol, definer, shown]),
            Self::Undefined { symbol, users, text } => (5, &[symbol, users, text]),
            Self::DuplicateWeak { symbol, file } => (2, &[symbol, file]),
            Self::MissingDebug { module, why } => (3, &[module, why]),
            Self::LoadConfig(missing) => {
                let tag = match missing {
                    LoadConfig::MissingGuardConfig => 0,
                    LoadConfig::MissingLoadConfig => 1,
                    LoadConfig::NoDependentLoadFlags => 2,
                    LoadConfig::NoGuardField(field) => 3 + *field as u8,
                };
                out.extend([4, tag]);
                return;
            }
            Self::Directive { file, text } => (6, &[file, text]),
            Self::Other(text) => (0, &[text]),
        };
        out.push(parts.0);
        for part in parts.1 {
            write_blob(out, part.as_bytes());
        }
    }

    /// Read a warning [`Warning::encode`] wrote.
    pub fn decode(cursor: &mut Cursor<'_>) -> Option<Self> {
        let [tag] = cursor.array::<1>()?;
        Some(match tag {
            0 => Self::Other(text_of(cursor)?),
            1 => Self::LocalImport {
                file: text_of(cursor)?,
                symbol: text_of(cursor)?,
                definer: text_of(cursor)?,
                shown: text_of(cursor)?,
            },
            5 => Self::Undefined { symbol: text_of(cursor)?, users: text_of(cursor)?, text: text_of(cursor)? },
            2 => Self::DuplicateWeak { symbol: text_of(cursor)?, file: text_of(cursor)? },
            3 => Self::MissingDebug { module: text_of(cursor)?, why: text_of(cursor)? },
            6 => Self::Directive { file: text_of(cursor)?, text: text_of(cursor)? },
            4 => Self::LoadConfig(match cursor.array::<1>()? {
                [0] => LoadConfig::MissingGuardConfig,
                [1] => LoadConfig::MissingLoadConfig,
                [2] => LoadConfig::NoDependentLoadFlags,
                [field @ 3..=5] => LoadConfig::NoGuardField(GuardField::ALL[usize::from(field - 3)]),
                _ => return None,
            }),
            _ => return None,
        })
    }
}

fn text_of(cursor: &mut Cursor<'_>) -> Option<String> {
    Some(String::from_utf8_lossy(cursor.blob()?).into_owned())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn warnings_round_trip_and_print_as_before() {
        let warnings = [
            Warning::LocalImport {
                file: "a.obj".into(),
                symbol: "f".into(),
                definer: "b.obj".into(),
                shown: "f".into(),
            },
            Warning::DuplicateWeak { symbol: "hook".into(), file: "b.obj".into() },
            Warning::MissingDebug { module: "m.obj".into(), why: "no PDB".into() },
            LoadConfig::NoGuardField(GuardField::EhContinuationCount).into(),
            LoadConfig::MissingLoadConfig.into(),
            Warning::Other("plain".into()),
            Warning::Directive { file: "d.obj".into(), text: ".drectve `-x' unrecognized".into() },
            Warning::Undefined { symbol: "u".into(), users: "a.obj\n".into(), text: "undefined symbol `u`".into() },
        ];
        let mut bytes = Vec::new();
        warnings.iter().for_each(|w| w.encode(&mut bytes));
        let mut cursor = Cursor::new(&bytes);
        for warning in &warnings {
            assert_eq!(Warning::decode(&mut cursor).as_ref(), Some(warning));
        }
        assert!(cursor.is_done());
        assert_eq!(warnings[0].to_string(), "a.obj: locally defined symbol imported: f (defined in b.obj) [LNK4217]");
        assert!(warnings[6].mentions("d.obj"));
        assert_eq!(warnings[6].to_string(), ".drectve `-x' unrecognized");
        assert_eq!(warnings[1].to_string(), "duplicate symbol: hook\n>>> defined at b.obj");
        assert_eq!(
            warnings[3].to_string(),
            "'_load_config_used' structure too small to include GuardEHContinuationCount"
        );
    }
}
