//! Shared fixture for the COMMON provider import tests: a `provider.dll`
//! import library, a consumer that points into the provider, and the warm
//! and fresh link and comparison steps each generation repeats.

use crate::support::{assemble_for, coff_imports, pdb_contributions, pdb_publics, provider_library};
use bald_pe_incr_model::Resolved;
use bald_pe_incr_pseudo_state::View;
use bald_pe_incr_state::state::State;
use bald_test_support_base::bald_executable;
use bald_test_support_pe::pe::{P, read_at_rva, run};
use std::cell::RefCell;
use std::collections::{BTreeMap, btree_map::Entry};
use std::fmt;
use std::path::PathBuf;
use std::process::Command;

/// One PE target the COMMON tests link for.
pub(crate) struct Target {
    pub(crate) target: &'static str,
    pub(crate) machine: &'static str,
    pub(crate) dll_machine: &'static str,
    /// The provider symbol, with the target's C prefix.
    pub(crate) base: &'static str,
    /// The pointer-sized data directive and its width.
    pub(crate) pointer: &'static str,
    pub(crate) width: usize,
}

pub(crate) const X64: Target = Target {
    target: "x86_64-w64-windows-gnu",
    machine: "x64",
    dll_machine: "i386:x86-64",
    base: "values",
    pointer: ".quad",
    width: 8,
};

pub(crate) const X86: Target = Target {
    target: "i686-w64-windows-gnu",
    machine: "x86",
    dll_machine: "i386",
    base: "_values",
    pointer: ".long",
    width: 4,
};

pub(crate) const ARM64: Target = Target {
    target: "aarch64-pc-windows-msvc",
    machine: "arm64",
    dll_machine: "arm64",
    base: "values",
    pointer: ".quad",
    width: 8,
};

pub(crate) const TARGETS: [Target; 3] = [X64, X86, ARM64];

impl Target {
    pub(crate) fn runtime(&self) -> &'static str {
        if self.machine == "x86" { "__pei386_runtime_relocator" } else { "_pei386_runtime_relocator" }
    }
}

/// The provider sizes and `/ALIGNCOMM` of each generation: a smaller
/// coalesced provider, an alignment-only change, and removals which leave
/// another provider or restore the DLL.
pub(crate) const GENERATIONS: [(Option<u64>, Option<u64>, u64); 9] = [
    (None, None, 4),
    (Some(64), None, 4),
    (Some(8192), Some(32), 4),
    (Some(16), Some(32), 1024),
    (None, Some(32), 1024),
    (None, None, 4),
    (Some(128), Some(64), 4),
    (Some(32), Some(64), 4),
    (None, None, 4),
];

/// The link options one test case varies.
#[derive(Clone, Copy)]
pub(crate) struct Variant {
    pub(crate) derived: bool,
    pub(crate) pdb: bool,
    pub(crate) hashed: bool,
    pub(crate) merged: Option<&'static str>,
    pub(crate) start_common: bool,
}

impl fmt::Display for Variant {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self { derived, pdb, hashed, merged, start_common } = self;
        write!(f, "derived={derived} pdb={pdb} hashed={hashed} merged={merged:?} start_common={start_common}")
    }
}

impl Variant {
    /// The name the consumer references: an alternate name when `derived`.
    pub(crate) fn source(&self, target: &Target) -> &'static str {
        if self.derived { "alias" } else { target.base }
    }

    /// The generations a case links, skipping the first when it starts with
    /// a COMMON provider.
    pub(crate) fn generations(&self) -> impl Iterator<Item = (usize, (Option<u64>, Option<u64>, u64))> {
        GENERATIONS.into_iter().skip(usize::from(self.start_common)).enumerate()
    }
}

/// `.comm` for `base` of `size` bytes, with its `/ALIGNCOMM` directive.
pub(crate) fn common_directive(base: &str, size: Option<u64>, alignment: u64) -> String {
    size.map_or_else(String::new, |size| {
        format!(
            ".comm {base},{size},2\n.section .drectve,\"yn\"\n.ascii \" -aligncomm:{base},{}\"\n",
            u64::trailing_zeros(alignment)
        )
    })
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct ArchiveInputs {
    thin: bool,
    members: Vec<(&'static str, Vec<u8>)>,
}

/// Inputs shared by the variants of one test on one COFF target.
pub(crate) struct FixtureInputs {
    target: &'static Target,
    provider_lib: Vec<u8>,
    objects: RefCell<BTreeMap<(String, String), Vec<u8>>>,
    archives: RefCell<BTreeMap<ArchiveInputs, Vec<u8>>>,
}

impl FixtureInputs {
    pub(crate) fn new(target: &'static Target) -> Self {
        let t = P::new();
        provider_library(&t, target.dll_machine, "values DATA\n");
        Self {
            target,
            provider_lib: std::fs::read(t.path("provider.lib")).unwrap(),
            objects: RefCell::default(),
            archives: RefCell::default(),
        }
    }

    pub(crate) fn fixture(&self) -> Fixture<'_> {
        let t = P::new();
        std::fs::write(t.path("provider.lib"), &self.provider_lib).unwrap();
        Fixture { t, inputs: self }
    }
}

pub(crate) struct Fixture<'a> {
    pub(crate) t: P,
    inputs: &'a FixtureInputs,
}

impl Fixture<'_> {
    pub(crate) fn path(&self, name: &str) -> PathBuf {
        self.t.path(name)
    }

    pub(crate) fn exe(&self, prefix: &str) -> PathBuf {
        self.t.path(&format!("{prefix}.exe"))
    }

    /// Each variant gets its own writable object. These assembly strings have
    /// no includes or debug paths, so the target, basename and source determine its bytes.
    pub(crate) fn compile(&self, name: &str, source: String) {
        let object = self.path(&format!("{name}.obj"));
        match self.inputs.objects.borrow_mut().entry((name.to_owned(), source)) {
            Entry::Occupied(entry) => std::fs::write(object, entry.get()).unwrap(),
            Entry::Vacant(entry) => {
                assemble_for(&self.t, self.inputs.target.target, name, &entry.key().1);
                entry.insert(std::fs::read(object).unwrap());
            }
        }
    }

    /// llvm-ar's deterministic archives depend on the ordered names and bytes of their members.
    /// Thin members are relative to the archive, alongside it in each fixture.
    pub(crate) fn archive(&self, name: &str, thin: bool, members: &[&'static str]) {
        let inputs = ArchiveInputs {
            thin,
            members: members.iter().map(|&member| (member, std::fs::read(self.path(member)).unwrap())).collect(),
        };
        let archive = self.path(name);
        // Replace the archive on every edit, including a reuse of previously seen inputs.
        if archive.exists() {
            std::fs::remove_file(&archive).unwrap();
        }
        match self.inputs.archives.borrow_mut().entry(inputs) {
            Entry::Occupied(entry) => std::fs::write(archive, entry.get()).unwrap(),
            Entry::Vacant(entry) => {
                run(Command::new("llvm-ar")
                    .current_dir(self.path(""))
                    .args([if thin { "rcsDT" } else { "rcsD" }, name])
                    .args(members));
                entry.insert(std::fs::read(archive).unwrap());
            }
        }
    }

    /// `consumer.obj`: the entry point, the runtime relocator, and `pointer`
    /// at `source+12`, followed by `tail`.
    pub(crate) fn compile_consumer(&self, source: &str, tail: &str) {
        let Target { pointer, .. } = self.inputs.target;
        let runtime = self.inputs.target.runtime();
        self.compile(
            "consumer",
            format!(
                ".text\n.globl entry,{runtime}\nentry:\n{runtime}: ret\n.data\n.globl pointer\npointer: {pointer} {source}+12\n{tail}"
            ),
        );
    }

    /// `unchanged.obj`: a large sentinel object no generation edits.
    pub(crate) fn compile_unchanged(&self) {
        self.compile("unchanged", ".data\n.globl sentinel\nsentinel: .quad 0x123456789abcdef0\n.zero 65536\n".into());
    }

    /// A bald `/incremental` command writing `fresh.exe` from an empty cache,
    /// or `warm.exe` from its cache; the caller adds inputs and the cache.
    pub(crate) fn link_command(&self, fresh: bool) -> Command {
        let prefix = prefix(fresh);
        if fresh {
            let _ = std::fs::remove_file(self.path("fresh.cache"));
            let _ = std::fs::remove_file(self.path("fresh.cache.pe-incr"));
        }
        let mut command = Command::new(bald_executable());
        command
            .args([
                "--no-fork",
                "--threads=1",
                "--stats",
                "--enable-auto-import",
                "/incremental",
                "/nodefaultlib",
                "/entry:entry",
                "/subsystem:console",
                "/opt:noref",
                "/safeseh:no",
            ])
            .arg(format!("/machine:{}", self.inputs.target.machine))
            .arg(format!("/out:{}", self.exe(prefix).display()));
        command
    }

    pub(crate) fn cache(&self, fresh: bool) -> PathBuf {
        self.path(&format!("{}.cache", prefix(fresh)))
    }

    /// Add the cache and `variant`'s options, run, and return stderr.
    pub(crate) fn link_variant(&self, mut command: Command, fresh: bool, variant: &Variant) -> String {
        let prefix = prefix(fresh);
        command.env("BALD_CACHE", self.cache(fresh));
        if let Some(merged) = variant.merged {
            command.arg(format!("/merge:{merged}"));
        }
        if variant.derived {
            command.arg(format!("/alternatename:alias={}", self.inputs.target.base));
        }
        if variant.hashed {
            command.arg("--build-id");
        }
        if variant.pdb {
            command.arg("/debug:full").arg(format!("/pdb:{}", self.path(&format!("{prefix}.pdb")).display()));
        }
        finish_link(&mut command, &format!("{} {variant}", self.inputs.target.target))
    }

    /// The raw state of the warm or fresh cache, for [`State::decode`].
    pub(crate) fn state_bytes(&self, fresh: bool) -> Vec<u8> {
        std::fs::read(self.path(&format!("{}.cache.pe-incr", prefix(fresh)))).unwrap()
    }

    /// The DLL names and imported symbols of the warm and fresh images.
    pub(crate) fn imports(&self) -> [Vec<String>; 2] {
        coff_imports(&self.t, |report| {
            report
                .lines()
                .map(str::trim)
                .filter(|line| line.starts_with("Name:") || line.starts_with("Symbol:"))
                .map(str::to_owned)
                .collect()
        })
    }

    /// Check one generation's warm and fresh links agree on the provider's
    /// binding (a COMMON definition of `size`, the DLL import, or the
    /// `absolute` value), the unchanged bytes, and the PDB. Returns the
    /// COMMON span for the next generation's `old_span`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn check_generation(
        &self,
        variant: &Variant,
        generation: usize,
        state: &State<'_>,
        fresh_state: &State<'_>,
        size: Option<u64>,
        alignment: u64,
        absolute: Option<u64>,
        old_span: Option<(u64, u64)>,
    ) -> Option<(u64, u64)> {
        let Target { target, machine, base, width, .. } = self.inputs.target;
        let source = variant.source(self.inputs.target);
        let context = format!("{target} generation={generation} {variant}");
        let view = View::parse(state.pseudo.as_deref().unwrap()).unwrap();
        assert_eq!(view.table.used, u32::from(size.is_none() && absolute.is_none()));
        let iats = if size.is_none() && absolute.is_none() {
            coff_imports(&self.t, |report| {
                let rva = report.lines().find_map(|line| line.trim().strip_prefix("ImportAddressTableRVA:")).unwrap();
                Some(u64::from_str_radix(rva.trim().trim_start_matches("0x"), 16).unwrap())
            })
        } else {
            [None; 2]
        };
        for ((prefix, selected), iat) in [("warm", state), ("fresh", fresh_state)].into_iter().zip(iats) {
            let expected = match (selected.resolve(source.as_bytes()), size, absolute) {
                (Some(Resolved::Defined { rva, out }), Some(size), _) => {
                    let output = &selected.outputs[out as usize];
                    assert!(rva >= output.rva && rva + size <= output.rva + output.size);
                    assert!(rva.is_multiple_of(size.next_power_of_two().clamp(1, 16)));
                    assert!(
                        rva.is_multiple_of(alignment),
                        "{prefix} {context}: selected RVA {rva:#x} /ALIGNCOMM {alignment} is stale"
                    );
                    assert_eq!(
                        selected.resolve(source.as_bytes()),
                        selected.resolve(base.as_bytes()),
                        "{prefix} {context}: stale source alias"
                    );
                    if variant.merged.is_some() {
                        assert_eq!(
                            read_at_rva(&self.exe(prefix), rva, size as usize),
                            vec![0; size as usize],
                            "{prefix}: newly exposed COMMON bytes must be zero"
                        );
                    }
                    selected.image_base + rva + 12
                }
                (Some(Resolved::Address(rva)), None, None) => {
                    assert_eq!(Some(rva), iat);
                    selected.image_base + rva + 12
                }
                (Some(Resolved::Absolute(value)), None, Some(expected)) => {
                    assert_eq!(value, expected);
                    value + 12
                }
                other => panic!("{prefix} COMMON binding class {other:?}"),
            };
            let Some(Resolved::Defined { rva, .. }) = selected.resolve(b"pointer") else {
                panic!("missing consumer");
            };
            assert_eq!(read_at_rva(&self.exe(prefix), rva, *width), &expected.to_le_bytes()[..*width]);
        }
        for (prefix, selected) in [("warm", state), ("fresh", fresh_state)] {
            let Some(Resolved::Defined { rva, .. }) = selected.resolve(b"sentinel") else {
                panic!("missing sentinel");
            };
            assert_eq!(read_at_rva(&self.exe(prefix), rva, 8), 0x123456789abcdef0u64.to_le_bytes());
            let Some(Resolved::Defined { rva, .. }) = selected.resolve(b"entry") else {
                panic!("missing entry");
            };
            let expected: &[u8] = if *machine == "arm64" { &[0xc0, 0x03, 0x5f, 0xd6] } else { &[0xc3] };
            assert_eq!(read_at_rva(&self.exe(prefix), rva, expected.len()), expected);
        }
        let span = match (state.resolve(base.as_bytes()), size) {
            (Some(Resolved::Defined { rva, .. }), Some(size)) => Some((rva, size)),
            _ => None,
        };
        if variant.hashed {
            let guid = |prefix: &str| {
                let image = std::fs::read(self.exe(prefix)).unwrap();
                let at = image.windows(4).position(|b| b == b"RSDS").unwrap();
                image[at + 4..at + 20].to_vec()
            };
            assert_eq!(guid("warm"), guid("fresh"), "{context}: deterministic GUID differs from fresh link");
        }
        if variant.pdb {
            let [actual, expected] = pdb_publics(&self.t);
            assert_eq!(
                actual.keys().collect::<Vec<_>>(),
                expected.keys().collect::<Vec<_>>(),
                "{context}: PDB public membership"
            );
            for (name, (rva, flags)) in &actual {
                if let Some(Resolved::Defined { rva: target, .. } | Resolved::Address(target)) =
                    state.resolve(name.as_bytes())
                {
                    assert_eq!(*rva, target, "{name}: stale COMMON public");
                }
                assert_eq!(*flags, expected[name].1, "{context}: {name} PDB public flags");
            }
            let contributions = pdb_contributions(&self.path("warm.pdb"), &self.exe("warm"));
            if let Some(span) = span {
                assert!(contributions.contains(&span), "{context}: absent COMMON contribution {span:?}");
            }
            if let Some(old) = old_span.filter(|old| Some(*old) != span) {
                assert!(!contributions.contains(&old), "{context}: stale COMMON contribution {old:?}");
            }
        }
        span
    }

    /// Relinking unchanged inputs is a null link which keeps `warm.exe`.
    pub(crate) fn assert_null_relink(&self, link: impl Fn(bool) -> String) {
        let before = std::fs::read(self.exe("warm")).unwrap();
        assert!(link(false).contains("null-link:"));
        assert_eq!(std::fs::read(self.exe("warm")).unwrap(), before);
    }
}

fn prefix(fresh: bool) -> &'static str {
    if fresh { "fresh" } else { "warm" }
}

/// Run a bald link which must succeed, returning its stderr.
pub(crate) fn finish_link(command: &mut Command, context: &str) -> String {
    let output = command.output().unwrap();
    assert!(output.status.success(), "{context}: {}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8(output.stderr).unwrap()
}
