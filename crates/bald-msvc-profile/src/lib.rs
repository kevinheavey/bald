//! Profile modes shared by the MSVC command line and the BC26 C2 companion.
//! The mode byte is followed by the UTF-8 PGD path and a terminating NUL.
//! An old companion must reject new combinations, never silently drop flags.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Mode {
    Train(Training),
    Optimize,
    Aggressive,
    Update,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Training {
    pub counter32: bool,
    pub exact: bool,
    pub path: bool,
    pub track_eh: bool,
}

impl Training {
    pub const NORMAL: Self = Self { counter32: false, exact: false, path: true, track_eh: true };
    pub const FAST: Self = Self { counter32: true, exact: false, path: false, track_eh: false };
}

impl Mode {
    pub fn training(self) -> bool {
        matches!(self, Self::Train(_))
    }

    pub fn tag(self) -> u8 {
        match self {
            Self::Train(Training::NORMAL) => b'i',
            Self::Train(Training::FAST) => b'f',
            Self::Train(t) => {
                0x80 | u8::from(t.counter32)
                    | u8::from(t.exact) << 1
                    | u8::from(t.path) << 2
                    | u8::from(t.track_eh) << 3
            }
            Self::Optimize => b'o',
            Self::Aggressive => b'a',
            Self::Update => b'u',
        }
    }

    pub fn decode(tag: u8) -> Option<Self> {
        Some(match tag {
            b'i' => Self::Train(Training::NORMAL),
            b'f' => Self::Train(Training::FAST),
            0x80..=0x8f => Self::Train(Training {
                counter32: tag & 1 != 0,
                exact: tag & 2 != 0,
                path: tag & 4 != 0,
                track_eh: tag & 8 != 0,
            }),
            b'o' => Self::Optimize,
            b'a' => Self::Aggressive,
            b'u' => Self::Update,
            _ => return None,
        })
    }
}

#[derive(Debug, Eq, PartialEq)]
pub struct Options {
    pub mode: Mode,
    pub database: Option<std::path::PathBuf>,
    pub memory: [Option<u32>; 2],
}

impl Options {
    pub fn new(mode: Mode) -> Self {
        Self { mode, database: None, memory: [None; 2] }
    }

    pub fn parse(key: &str, value: Option<&str>) -> Result<Self, &'static str> {
        let mut options = Self::new(match key {
            "genprofile" => Mode::Train(Training::NORMAL),
            "fastgenprofile" => Mode::Train(Training::FAST),
            "useprofile" => Mode::Optimize,
            _ => return Err("unknown MSVC profile mode"),
        });
        let Some(value) = value else { return Ok(options) };
        let mut seen = [false; 4];
        for part in value.split(',') {
            if let Some((name, value)) = part.split_once('=') {
                if name.eq_ignore_ascii_case("pgd") {
                    if value.is_empty() || options.database.replace(value.into()).is_some() {
                        return Err("expected one nonempty PGD filename");
                    }
                    continue;
                }
                if options.mode.training()
                    && (name.eq_ignore_ascii_case("memmin") || name.eq_ignore_ascii_case("memmax"))
                {
                    let size = value.parse::<u32>().map_err(|_| "invalid MSVC profile reservation size")?;
                    if options.memory[usize::from(name.eq_ignore_ascii_case("memmax"))].replace(size).is_some() {
                        return Err("duplicate MSVC profile reservation size");
                    }
                    continue;
                }
                return Err("unsupported MSVC profile option");
            }
            if options.mode == Mode::Optimize && part.eq_ignore_ascii_case("aggressive") {
                options.mode = Mode::Aggressive;
                continue;
            }
            let Mode::Train(ref mut training) = options.mode else { return Err("invalid /USEPROFILE argument") };
            let (index, field, setting) = match part.to_ascii_lowercase().as_str() {
                "counter32" => (0, &mut training.counter32, true),
                "counter64" => (0, &mut training.counter32, false),
                "exact" => (1, &mut training.exact, true),
                "noexact" => (1, &mut training.exact, false),
                "path" => (2, &mut training.path, true),
                "nopath" => (2, &mut training.path, false),
                "trackeh" => (3, &mut training.track_eh, true),
                "notrackeh" => (3, &mut training.track_eh, false),
                _ => return Err("unsupported MSVC training option"),
            };
            if seen[index] && *field != setting {
                return Err("conflicting MSVC training options");
            }
            seen[index] = true;
            *field = setting;
        }
        if let [Some(min), Some(max)] = options.memory
            && min > max
        {
            return Err("MSVC profile MEMMIN exceeds MEMMAX");
        }
        Ok(options)
    }
}

/// The version 2 record has a byte size and offsets in UTF-16 code units.
/// LINK compares the quoted training options and input spellings. It does
/// not need the working directory or the list of resolved CRT libraries.
pub fn link_info<'a>(
    command_line: &'a [&'a str],
    inputs: impl IntoIterator<Item = &'a str>,
) -> Result<Vec<u8>, &'static str> {
    // Keep explicit MSVC switches, omitting Bald's double-dash process
    // controls. Supply the input spellings separately from the parsed link.
    let options = command_line.iter().copied().filter(|arg| {
        let Some(option) = arg.strip_prefix(['/', '-']) else { return false };
        let key = option.split(':').next().unwrap_or_default();
        !key.is_empty() && key.bytes().all(|b| b.is_ascii_alphanumeric())
    });
    let mut bytes = vec![0; 24];
    bytes.extend("\0\"bald-pe.exe\"".encode_utf16().flat_map(u16::to_le_bytes));
    for arg in options.chain(inputs) {
        bytes.extend(b" \0\"\0");
        bytes.extend(arg.encode_utf16().flat_map(u16::to_le_bytes));
        bytes.extend(b"\"\0");
    }
    bytes.extend([0; 4]); // End of command and empty library list.
    let size = u32::try_from(bytes.len()).map_err(|_| "MSVC training command too long")?;
    for (slot, word) in bytes.as_chunks_mut::<4>().0.iter_mut().zip([size, 2, 12, 13, 0, size / 2 - 1]) {
        *slot = word.to_le_bytes();
    }
    Ok(bytes)
}
