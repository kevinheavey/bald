//! LLVM's drivers read most valued options with `getLastArg`, so only the
//! last occurrence's operand is validated: `--threads=x --threads=2` links.
//! A parser records an occurrence's error under its option's slot, and a
//! later occurrence of the same option replaces it.

/// The grammar an occurrence belongs to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Grammar {
    /// ld.lld and ld64.lld's ELF-style long options.
    ElfLld,
    /// ld.lld's MinGW driver, which forwards only the last occurrence.
    MingwLld,
    /// lld-link's `/name:value` and `-name:value`.
    Coff,
}

/// The option whose last occurrence alone is validated, if `arg` is one.
pub fn slot(arg: &str, grammar: Grammar) -> Option<&'static str> {
    if grammar == Grammar::Coff {
        if arg.starts_with("--rsp-quoting=") {
            return Some("rsp-quoting");
        }
        let key = arg.strip_prefix(['/', '-'])?;
        let key = key.split_once(':').map_or(key, |(key, _)| key);
        return COFF.iter().find(|(name, _)| key.eq_ignore_ascii_case(name)).map(|&(_, slot)| slot);
    }
    if !arg.starts_with('-') {
        return None;
    }
    // Joined without `=`: `-O2`, `--lto-O3`.
    if arg.starts_with("-O") {
        return Some("O");
    }
    let name = arg.trim_start_matches('-');
    if name.starts_with("lto-O") && (grammar == Grammar::MingwLld || arg.starts_with("--")) {
        return Some("lto-O");
    }
    if arg.starts_with("--lto-CGO") {
        return Some("lto-CGO");
    }
    let name = name.split_once('=').map_or(name, |(name, _)| name);
    let names = if grammar == Grammar::MingwLld { MINGW } else { ELF };
    names.iter().copied().find(|&option| option == name)
}

const ELF: &[&str] = &[
    "color-diagnostics",
    "compress-debug-sections",
    "error-limit",
    "hash-style",
    "image-base",
    "lto-partitions",
    "opt-remarks-hotness-threshold",
    "orphan-handling",
    "package-metadata",
    "rsp-quoting",
    "sort-section",
    "target2",
    "thinlto-jobs",
    "threads",
    "time-trace-granularity",
];

const MINGW: &[&str] = &[
    "error-limit",
    "file-alignment",
    "icf",
    "image-base",
    "major-os-version",
    "minor-os-version",
    "section-alignment",
    "subsystem",
    "threads",
];

/// lld-link's last-argument options, and the slot each shares.
const COFF: &[(&str, &str)] = &[
    ("align", "align"),
    ("base", "base"),
    ("filealign", "filealign"),
    ("guard", "guard"),
    ("lldemit", "lldemit"),
    ("lldltocachepolicy", "lldltocachepolicy"),
    ("machine", "machine"),
    ("manifest", "manifest"),
    ("manifestuac", "manifestuac"),
    ("order", "order"),
    ("osversion", "osversion"),
    ("pdbpagesize", "pdbpagesize"),
    ("brepro", "timestamp"),
    ("subsystem", "subsystem"),
    ("threads", "threads"),
    ("timestamp", "timestamp"),
    ("version", "version"),
];

/// Errors of occurrences no later occurrence has replaced, in command-line
/// order. Empty on almost every link.
#[derive(Default)]
pub struct Deferred(Vec<(&'static str, anyhow::Error)>);

impl Deferred {
    /// A new occurrence of `slot` replaces any earlier one's error.
    #[inline]
    pub fn replace(&mut self, slot: &'static str) {
        if !self.0.is_empty() {
            self.0.retain(|(owner, _)| *owner != slot);
        }
    }

    pub fn defer(&mut self, slot: &'static str, error: anyhow::Error) {
        self.0.push((slot, error));
    }

    /// The first error that stands once every occurrence has been read.
    pub fn finish(&mut self) -> anyhow::Result<()> {
        if self.0.is_empty() { Ok(()) } else { Err(self.0.remove(0).1) }
    }
}

#[cfg(test)]
mod tests {
    use super::{Deferred, Grammar, slot};

    #[test]
    fn slots_name_the_option_whatever_its_spelling() {
        for arg in ["--threads=x", "-threads", "--threads"] {
            assert_eq!(slot(arg, Grammar::ElfLld), Some("threads"), "{arg}");
        }
        assert_eq!(slot("-O=x", Grammar::ElfLld), Some("O"));
        assert_eq!(slot("--lto-O9", Grammar::ElfLld), Some("lto-O"));
        assert_eq!(slot("--subsystem", Grammar::ElfLld), None);
        assert_eq!(slot("--subsystem=x", Grammar::MingwLld), Some("subsystem"));
        assert_eq!(slot("/SUBSYSTEM:x", Grammar::Coff), Some("subsystem"));
        assert_eq!(slot("-Brepro", Grammar::Coff), Some("timestamp"));
        assert_eq!(slot("/opt:x", Grammar::Coff), None);
        assert_eq!(slot("a.o", Grammar::ElfLld), None);
    }

    #[test]
    fn a_later_occurrence_replaces_an_earlier_error() {
        let mut deferred = Deferred::default();
        deferred.replace("threads");
        deferred.defer("threads", anyhow::anyhow!("bad"));
        deferred.replace("threads");
        assert!(deferred.finish().is_ok());
        deferred.defer("threads", anyhow::anyhow!("bad"));
        deferred.replace("image-base");
        assert!(deferred.finish().is_err());
    }
}
