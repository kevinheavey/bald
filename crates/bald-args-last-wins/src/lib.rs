//! LLVM's drivers read most valued options with `getLastArg`, so only the
//! last occurrence's operand is validated: `--threads=x --threads=2` links.
//! A parser records an occurrence's error under its option's slot, and a
//! later occurrence of the same option replaces it.

/// The grammar an occurrence belongs to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Grammar {
    /// ld.lld's ELF-style long options.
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
        let key = before(key, ':');
        if key.eq_ignore_ascii_case("brepro") {
            return Some("timestamp");
        }
        return coff(key);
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
    let name = before(name, '=');
    if grammar == Grammar::MingwLld {
        // Use the destination of the translated lld-link argument. An
        // --Xlink option can replace it, even with a different spelling.
        // These two are validated by MinGW before translation.
        match name {
            "error-limit" => return Some("error-limit"),
            "icf" => return Some("icf"),
            _ => {}
        }
        return translated(name);
    }
    elf(name)
}

fn before(word: &str, delimiter: char) -> &str {
    match word.split_once(delimiter) {
        Some((name, _)) => name,
        None => word,
    }
}

const PDB_PAGE_SIZE: &str = "pdbpagesize";

// Define the two sides of every translation together. Expand to tests
// on literals so extraction sees the spelling and destination of each arm.
macro_rules! slots {
    (elf: [$($elf:literal,)*], coff: [$($coff:expr,)*], translated: [$($from:literal => $to:literal,)*]) => {
        fn elf(key: &str) -> Option<&'static str> {
            match key {
                $($elf => Some($elf),)*
                _ => None,
            }
        }

        fn translated(key: &str) -> Option<&'static str> {
            match key {
                $($from => Some($to),)*
                _ => None,
            }
        }

        fn coff(key: &str) -> Option<&'static str> {
            $(if key.eq_ignore_ascii_case($coff) { return Some($coff); })*
            $(if key.eq_ignore_ascii_case($to) { return Some($to); })*
            None
        }

        #[cfg(test)]
        const TRANSLATED: &[(&str, &str)] = &[$(($from, $to),)*];
    }
}

slots! {
    elf: [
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
    ],
    coff: [
        "guard",
        "lldemit",
        "lldltocachepolicy",
        "machine",
        "manifest",
        "manifestuac",
        "osversion",
        PDB_PAGE_SIZE,
        "timestamp",
        "version",
    ],
    // MinGW options whose effective value is checked by lld-link.
    // Compound versions go through COFF after component selection.
    translated: [
        "file-alignment" => "filealign",
        "image-base" => "base",
        "section-alignment" => "align",
        "subsystem" => "subsystem",
        "threads" => "threads",
    ]
}

/// One already recognized option, independent of the lifetime of the
/// mutable parser state. Keep its spelling borrowed until an error actually
/// needs a lookup. A successful parse with no pending errors pays no lookup.
#[must_use]
pub struct Occurrence<'a> {
    arg: &'a str,
    grammar: Option<Grammar>,
}

impl Occurrence<'_> {
    fn slot(&self) -> Option<&'static str> {
        self.grammar.and_then(|grammar| slot(self.arg, grammar))
    }

    /// Only a last-argument option can recover by reading the next option.
    #[cold]
    pub fn reject(self, errors: &mut Deferred, error: anyhow::Error) -> anyhow::Result<()> {
        let Some(slot) = self.slot() else { return Err(error) };
        errors.0.push((Owner::Last(slot), error));
        Ok(())
    }
}

/// Only last-argument errors can be replaced by another occurrence.
/// Map information accumulates, but is checked only with a map.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Owner {
    Last(&'static str),
    MapInfo,
}

/// Surviving errors in command-line order. Empty on almost every link.
#[derive(Default)]
pub struct Deferred(Vec<(Owner, anyhow::Error)>);

impl Deferred {
    /// Low-level compatibility API for callers that already have a slot.
    #[deprecated(note = "use begin to derive the destination from the recognized option")]
    pub fn replace(&mut self, slot: &'static str) {
        self.discard(Owner::Last(slot));
    }

    /// Low-level compatibility API for callers that already have a slot.
    #[deprecated(note = "use Occurrence::reject to retain the original destination")]
    pub fn defer(&mut self, slot: &'static str, error: anyhow::Error) {
        self.0.push((Owner::Last(slot), error));
    }

    #[inline]
    pub fn begin<'a>(&mut self, arg: &'a str, grammar: Option<Grammar>) -> Occurrence<'a> {
        let occurrence = Occurrence { arg, grammar };
        if !self.0.is_empty()
            && let Some(slot) = occurrence.slot()
        {
            self.discard(Owner::Last(slot));
        }
        occurrence
    }

    /// Only an option claimed by a COFF handler can replace a prior
    /// operand. An error from a last-argument option also claims the word.
    #[inline]
    pub fn coff(&mut self, arg: &str, result: anyhow::Result<bool>) -> anyhow::Result<bool> {
        if matches!(result, Ok(false)) || result.is_ok() && self.0.is_empty() {
            return result;
        }
        let occurrence = self.begin(arg, Some(Grammar::Coff));
        if let Err(error) = result {
            occurrence.reject(self, error)?;
        }
        Ok(true)
    }

    #[inline]
    fn discard(&mut self, owner: Owner) {
        self.0.retain(move |(key, _)| match (*key, owner) {
            (Owner::Last(a), Owner::Last(b)) => a != b,
            (Owner::MapInfo, Owner::MapInfo) => false,
            _ => true,
        });
    }

    pub fn map_info_error(&mut self, error: anyhow::Error) {
        self.0.push((Owner::MapInfo, error));
    }

    pub fn without_map(&mut self) {
        self.discard(Owner::MapInfo);
    }

    pub fn without_pdb(&mut self) {
        self.discard(Owner::Last(PDB_PAGE_SIZE));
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
    fn only_a_claimed_coff_word_can_replace_a_translated_error() {
        for &(mingw, coff) in super::TRANSLATED {
            let arg = format!("--{mingw}=bad");
            let forwarded = format!("/{}:good", coff.to_ascii_uppercase());
            for claimed in [false, true] {
                let mut errors = Deferred::default();
                let occurrence = errors.begin(&arg, Some(Grammar::MingwLld));
                occurrence.reject(&mut errors, anyhow::anyhow!("bad")).unwrap();
                assert_eq!(errors.coff(&forwarded, Ok(claimed)).unwrap(), claimed);
                assert_eq!(errors.finish().is_ok(), claimed, "{arg} {forwarded}");
            }
        }
    }

    #[test]
    fn errors_stay_in_order_of_surviving_occurrences() {
        let mut errors = Deferred::default();
        for (arg, diagnostic) in [("/base:x", "first"), ("/threads:y", "second"), ("-BASE:z", "third")] {
            assert!(errors.coff(arg, Err(anyhow::anyhow!(diagnostic))).unwrap());
        }
        assert_eq!(errors.finish().unwrap_err().to_string(), "second");
        assert_eq!(errors.finish().unwrap_err().to_string(), "third");
        assert!(errors.finish().is_ok());
    }

    #[test]
    fn a_later_occurrence_replaces_an_earlier_error() {
        for (later, ok) in [("--threads=2", true), ("--image-base=0x400000", false)] {
            let mut errors = Deferred::default();
            let first = errors.begin("--threads=bad", Some(Grammar::ElfLld));
            first.reject(&mut errors, anyhow::anyhow!("bad")).unwrap();
            let _later = errors.begin(later, Some(Grammar::ElfLld));
            assert_eq!(errors.finish().is_ok(), ok);
        }
    }

    #[test]
    fn a_disabled_output_discards_only_its_own_errors() {
        for map in [true, false] {
            let mut errors = Deferred::default();
            errors.map_info_error(anyhow::anyhow!("map"));
            errors.coff("/pdbpagesize:x", Err(anyhow::anyhow!("pdb"))).unwrap();
            if map {
                errors.without_pdb();
            } else {
                errors.without_map();
            }
            assert_eq!(errors.finish().unwrap_err().to_string(), if map { "map" } else { "pdb" });
            assert!(errors.finish().is_ok());
        }
    }
}
