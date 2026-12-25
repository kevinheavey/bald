pub mod relocation_packing;

/// `--android-memtag-mode`: how the kernel should report a tag mismatch.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MemtagMode {
    None,
    Sync,
    Async,
}

impl MemtagMode {
    /// The value the note carries, from Android's `NT_ANDROID_TYPE_MEMTAG`.
    fn bits(self) -> u32 {
        match self {
            MemtagMode::None => 0,
            MemtagMode::Async => 1,
            MemtagMode::Sync => 2,
        }
    }

    fn parse(mode: &str) -> Option<Self> {
        Some(match mode {
            "none" => MemtagMode::None,
            "sync" => MemtagMode::Sync,
            "async" => MemtagMode::Async,
            _ => return None,
        })
    }
}

/// DT_AARCH64_MEMTAG_MODE, DT_AARCH64_MEMTAG_HEAP and DT_AARCH64_MEMTAG_STACK.
pub const DT_AARCH64_MEMTAG: [i64; 3] = [0x7000_0009, 0x7000_000b, 0x7000_000c];

/// A memory-tagging request, in either spelling. LLD 23's `-z memtag-mode=`,
/// `-z memtag-heap` and `-z memtag-stack` give a dynamic AArch64 output its
/// DT_AARCH64_MEMTAG_* tags and, with `--android-memtag-note`, Android's
/// `.note.android.memtag`. LLD's older `--android-memtag-mode` family, which
/// Clang up to 22 passes, asks for the note as well (Bald writes it on any
/// target).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Memtag {
    mode: Option<MemtagMode>,
    heap: bool,
    stack: bool,
    /// `--android-memtag-note`; as in LLD 23, a later `--no-` form does not
    /// cancel it.
    note: bool,
    /// Set by the `--android-memtag-*` spellings.
    legacy: bool,
}

impl Memtag {
    /// An LLD 23 `-z` keyword; false when `kw` is none of them.
    pub fn z_keyword(&mut self, kw: &str) -> anyhow::Result<bool> {
        match kw {
            "memtag-heap" => self.heap = true,
            "memtag-stack" => self.stack = true,
            _ => {
                let Some(mode) = kw.strip_prefix("memtag-mode=") else {
                    return Ok(false);
                };
                self.mode = Some(
                    MemtagMode::parse(mode).ok_or_else(|| anyhow::anyhow!("unknown -z memtag-mode= value: {mode}"))?,
                );
            }
        }
        Ok(true)
    }

    /// A `--android-memtag-*` long option; false when `arg` is none of them.
    /// `value` takes the separate argument of `--android-memtag-mode`.
    pub fn long_option<'a>(
        &mut self,
        arg: &'a str,
        value: impl FnOnce() -> anyhow::Result<&'a str>,
    ) -> anyhow::Result<bool> {
        let mode = match arg {
            "--android-memtag-note" => {
                self.note = true;
                return Ok(true);
            }
            "--no-android-memtag-note" => return Ok(true),
            "--android-memtag-heap" | "--no-android-memtag-heap" => {
                self.heap = !arg.starts_with("--no-");
                return Ok(true);
            }
            "--android-memtag-stack" | "--no-android-memtag-stack" => {
                self.stack = !arg.starts_with("--no-");
                return Ok(true);
            }
            "--android-memtag-mode" => value()?,
            _ => match arg.strip_prefix("--android-memtag-mode=") {
                Some(mode) => mode,
                None => return Ok(false),
            },
        };
        self.mode = Some(
            MemtagMode::parse(mode)
                .ok_or_else(|| anyhow::anyhow!("--android-memtag-mode: expected none, sync or async, got {mode}"))?,
        );
        self.legacy = true;
        Ok(true)
    }

    /// LLD 23 drops the switches, with a warning each, when no mode tags
    /// memory.
    pub fn settle(&mut self, mut warn: impl FnMut(&str)) {
        if self.legacy || self.tags().is_some() {
            return;
        }
        for (given, name) in
            [(self.stack, "-z memtag-stack"), (self.heap, "-z memtag-heap"), (self.note, "--android-memtag-note")]
        {
            if given {
                warn(&format!("-z memtag-mode is none, leaving {name} a no-op"));
            }
        }
        *self = Self::default();
    }

    fn tags(&self) -> Option<MemtagMode> {
        self.mode.filter(|mode| *mode != MemtagMode::None)
    }

    /// The note's descriptor word, when the output carries the note.
    pub fn note_bits(&self, aarch64: bool) -> Option<u32> {
        let mode = self.tags().filter(|_| self.legacy || self.note && aarch64)?;
        Some(mode.bits() | u32::from(self.heap) << 2 | u32::from(self.stack) << 3)
    }

    /// The values of [`DT_AARCH64_MEMTAG`], when a dynamic output takes them.
    pub fn dynamic_tags(&self, aarch64: bool) -> Option<[bool; 3]> {
        let mode = self.tags().filter(|_| aarch64)?;
        Some([mode == MemtagMode::Async, self.heap, self.stack])
    }
}

/// A loadable image written without the ELF around it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RawFormat {
    /// The bytes, laid out by load address (`objcopy -O binary`).
    Binary,
    /// Intel HEX records.
    Ihex,
    /// Motorola S-records.
    Srec,
    /// Motorola records preceded by GNU symbol records.
    Symbolsrec,
}

impl RawFormat {
    pub fn name(self) -> &'static str {
        match self {
            Self::Binary => "binary",
            Self::Ihex => "ihex",
            Self::Srec => "srec",
            Self::Symbolsrec => "symbolsrec",
        }
    }

    /// The BFD target name, as `--oformat` and `OUTPUT_FORMAT` spell it.
    pub fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "binary" => Self::Binary,
            "ihex" => Self::Ihex,
            "srec" => Self::Srec,
            "symbolsrec" => Self::Symbolsrec,
            _ => return None,
        })
    }
}

/// Descriptor sizes for the supported ELF content-hash styles. The 32-byte
/// style uses SHA-256. The others use Bald's non-cryptographic content hash.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BuildIdHash {
    Fast = 8,
    Md5 = 16,
    Sha1 = 20,
    Sha256 = 32,
}

impl BuildIdHash {
    /// The styles that both GNU ld and LLD know, except those that depend on more than the name.
    pub fn styled(style: &str) -> Option<Option<Self>> {
        Some(match style {
            "none" => None,
            "sha1" | "tree" => Some(Self::Sha1),
            "md5" => Some(Self::Md5),
            "fast" => Some(Self::Fast),
            _ => return None,
        })
    }
}

/// GNU ld accepts a complete base-zero integer as a fallback entry address.
/// Use the same grammar when deciding whether to introduce an undefined symbol.
pub fn gnu_entry_address(text: &str) -> Option<u64> {
    if text.is_empty() {
        return Some(0);
    }
    let body = text.trim_start_matches([' ', '\t', '\n', '\r', '\x0b', '\x0c']);
    let (negative, body) = if let Some(body) = body.strip_prefix('-') {
        (true, body)
    } else {
        (false, body.strip_prefix('+').unwrap_or(body))
    };
    let (radix, digits) = if let Some(bits) = body.strip_prefix("0b").or_else(|| body.strip_prefix("0B")) {
        (2, bits)
    } else if let Some(hex) = body.strip_prefix("0x").or_else(|| body.strip_prefix("0X")) {
        (16, hex)
    } else if body.starts_with('0') {
        (8, body)
    } else {
        (10, body)
    };
    if digits.is_empty() || !digits.chars().all(|digit| digit.is_digit(radix)) {
        return None;
    }
    Some(match u64::from_str_radix(digits, radix) {
        Ok(value) if negative => value.wrapping_neg(),
        Ok(value) => value,
        Err(_) => u64::MAX,
    })
}
