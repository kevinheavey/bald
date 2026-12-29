pub mod input;
pub mod pe;

use bald_input_cache_patch::PatchPlan;

pub enum FastVerdict {
    /// The localized proof declined; structural replanning may still retain work.
    Full(FastRelinkMiss),
    /// The existing output is correct once these cache bookkeeping writes
    /// and the observable output-mtime bump are committed.
    Null(NullUpdatePlan),
    /// Shape-preserving input drift can be applied to the existing output.
    Patch(FastPatchPlan),
}

impl From<Result<NullUpdatePlan, FastRelinkMiss>> for FastVerdict {
    fn from(proof: Result<NullUpdatePlan, FastRelinkMiss>) -> Self {
        proof.map_or_else(Self::Full, Self::Null)
    }
}

/// Why the read-only fast-relink proof declined. These are compact stage
/// outcomes rather than allocated diagnostics, so retaining the reason adds
/// no filesystem work and no strings to the hot proof.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FastRelinkMiss {
    CacheDisabled,
    CacheUnavailable,
    CommandChanged,
    NullVetoed,
    NullOnly,
    ManifestMissing,
    OutputChanged,
    /// The existing output is the recorded file, of the recorded size, and
    /// its times moved: perhaps a build tool set them (Siso gives a step's
    /// outputs one new time when one came out unchanged). Only a proof of
    /// its contents (a re-placing patch's image digest) may reuse it.
    OutputTimesChanged,
    ManifestRejected,
    InputProofFailed,
    PatchProofFailed,
    MapNeedsRebuild,
    InspectionBytePolicy {
        bytes: u64,
        limit: u64,
    },
    InspectionFilePolicy {
        candidates: usize,
        limit: usize,
    },
    ResizeCountPolicy {
        limit: usize,
    },
    OrderingInputsChanged,
    ErratumCodeChanged,
    GdbIndexChanged,
    CompressedOutputChanged,
    FoldingInputsChanged,
    EndbrRewrite,
    LandingPadState,
    ErratumState,
    ErratumProof,
    ErratumCapacity,
}

impl FastRelinkMiss {
    pub fn kind(self) -> bald_relink_reason::Kind {
        use bald_relink_reason::Kind;
        match self {
            Self::InspectionBytePolicy { .. } | Self::InspectionFilePolicy { .. } | Self::ResizeCountPolicy { .. } => {
                Kind::Performance
            }
            Self::CacheDisabled
            | Self::CacheUnavailable
            | Self::ManifestMissing
            | Self::LandingPadState
            | Self::ErratumState => Kind::State,
            Self::OrderingInputsChanged
            | Self::ErratumCodeChanged
            | Self::ErratumCapacity
            | Self::GdbIndexChanged
            | Self::CompressedOutputChanged
            | Self::FoldingInputsChanged
            | Self::EndbrRewrite
            | Self::MapNeedsRebuild => Kind::Capability,
            Self::CommandChanged
            | Self::NullVetoed
            | Self::NullOnly
            | Self::OutputChanged
            | Self::OutputTimesChanged
            | Self::ManifestRejected
            | Self::InputProofFailed
            | Self::PatchProofFailed
            | Self::ErratumProof => Kind::Proof,
        }
    }
}
impl std::fmt::Display for FastRelinkMiss {
    #[expect(clippy::wildcard_enum_match_arm)]
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InspectionBytePolicy { bytes, limit } => {
                return write!(
                    f,
                    "performance policy: inspecting {bytes} candidate bytes exceeds the {limit}-byte budget"
                );
            }
            Self::InspectionFilePolicy { candidates, limit } => {
                return write!(
                    f,
                    "performance policy: changed-input inspection stopped with {candidates} candidates and a {limit}-file patch ceiling"
                );
            }
            Self::ResizeCountPolicy { limit } => {
                return write!(f, "performance policy: more than {limit} resized inputs require structural replanning");
            }
            _ => {}
        }
        write!(f, "{}: ", self.kind())?;
        f.write_str(match self {
            Self::CacheDisabled => "the cache is disabled for this link",
            Self::CacheUnavailable => "no compatible cache is available",
            Self::CommandChanged => "the command line changed",
            Self::NullVetoed => {
                "the previous link prepared no cache, ran LTO or wrote side outputs, so nothing of it can be reused"
            }
            Self::NullOnly => "the previous link ran LTO, so only an unchanged relink can reuse it",
            Self::ManifestMissing => "the cache has no input manifest",
            Self::OutputChanged => "the existing output changed outside the linker",
            Self::OutputTimesChanged => "the existing output's times moved (a build tool may have set them)",
            Self::ManifestRejected => "the cached input manifest is invalid or incompatible",
            Self::InputProofFailed => "an input could not be proven unchanged or stable",
            Self::OrderingInputsChanged => "changed input bytes affect section ordering",
            Self::ErratumCodeChanged => "changed code can need new Cortex-A53 erratum stubs",
            Self::GdbIndexChanged => "changed inputs need a rebuilt .gdb_index",
            Self::CompressedOutputChanged => "changed inputs reach a compressed output section",
            Self::FoldingInputsChanged => "changed sections can fold or unfold under --icf",
            Self::EndbrRewrite => "-z rewrite-endbr must revisit changed code",
            Self::ErratumState => "erratum facts are missing for this source generation",
            Self::ErratumProof => "the current image does not prove the cached erratum repairs",
            Self::ErratumCapacity => "the existing code slot has no room for the erratum repair",
            Self::LandingPadState => "landing-pad facts are missing for this source generation",
            Self::MapNeedsRebuild => "side-output contract: the link map needs a new layout or a valid recorded map",
            Self::PatchProofFailed => "changed inputs are not safely patchable",
            Self::InspectionBytePolicy { .. } | Self::InspectionFilePolicy { .. } | Self::ResizeCountPolicy { .. } => {
                unreachable!()
            }
        })
    }
}

pub struct FastPatchPlan {
    /// Output-file mutations, intentionally free of cache bookkeeping.
    pub output: PatchPlan,
    /// Cache changes to commit only after the output patch succeeds.
    pub cache: CacheUpdatePlan,
}

#[derive(Default)]
pub struct CacheUpdatePlan {
    pub code_root: Option<[u8; 16]>,
    pub repairs: Vec<CacheMtimeRepair>,
    pub rename: Option<CacheRenamePlan>,
    /// The output was gone and the copy kept beside the cache was put back:
    /// it is the cached output, though a new file.
    pub output_restored: bool,
    /// Warnings the cached link gave that this one repeats, as GNU ld
    /// gives them on every link.
    pub warnings: Vec<String>,
}

impl CacheUpdatePlan {
    /// The path used to index this input in the previous cache generation.
    #[inline]
    pub fn cached_path<'a>(&'a self, path: &'a str) -> &'a str {
        self.rename
            .as_ref()
            .and_then(|rename| rename.renamed.iter().find(|(_, new)| new == path))
            .map_or(path, |(old, _)| old.as_str())
    }
}

/// Cache bookkeeping before a patch is chosen. A null verdict can never
/// carry a replacement code root. Only a patch takes the mutable plan.
///
/// ```compile_fail,E0594
/// let mut plan = bald_fast_relink_plan::NullUpdatePlan::default();
/// plan.code_root = Some([1; 16]);
/// ```
#[repr(transparent)]
#[derive(Default)]
pub struct NullUpdatePlan(CacheUpdatePlan);

impl NullUpdatePlan {
    #[inline]
    pub fn new(
        repairs: Vec<CacheMtimeRepair>,
        rename: Option<CacheRenamePlan>,
        output_restored: bool,
        warnings: Vec<String>,
    ) -> Self {
        Self(CacheUpdatePlan { code_root: None, repairs, rename, output_restored, warnings })
    }

    #[inline]
    pub fn into_update(self) -> CacheUpdatePlan {
        self.0
    }
}

impl std::ops::Deref for NullUpdatePlan {
    type Target = CacheUpdatePlan;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

#[test]
fn promoting_a_null_plan_preserves_bookkeeping() {
    let null = NullUpdatePlan::new(Vec::new(), None, true, vec!["warning".into()]);
    assert_eq!(null.code_root, None);
    let mut patch = null.into_update();
    assert_eq!(patch.code_root, None);
    assert!(patch.output_restored);
    assert_eq!(patch.warnings, ["warning"]);
    patch.code_root = Some([1; 16]);
    assert_eq!(patch.code_root, Some([1; 16]));
}

/// A content-proven input whose cached timestamp can be refreshed.
pub struct CacheMtimeRepair {
    pub path: String,
    pub note_mtime_off: usize,
    pub entry_mtime_off: Option<usize>,
    /// Present when a stable file-handle read already proved the timestamp.
    /// Small serial probes deliberately defer the final stat to commit time.
    pub verified_time: Option<bald_input_name::NoteTime>,
}

/// Same-length cache-file path replacements for a positional rename hit.
/// The relaxed header is invalidated first and restored last, so a torn
/// update can only force a later full link.
pub struct CacheRenamePlan {
    pub key_checks: Vec<(usize, u32)>,
    pub writes: Vec<(usize, String)>,
    /// Each renamed direct input, from its cached path to its current one.
    pub renamed: Vec<(String, String)>,
    pub args_hash: u64,
    pub rename_args_hash: u64,
}

/// A proof for a format that patches its own output: every input that is
/// not provably unchanged, with its new bytes, and the cache bookkeeping for
/// the rest. The format proves the patch and commits both.
pub struct ForeignChanges {
    pub cache: CacheUpdatePlan,
    pub files: Vec<ChangedInput>,
    /// For a link whose command line differs from the cached one only in
    /// rustc's codegen-unit objects, how its direct inputs differ.
    pub churn: Option<Churn>,
}

impl ForeignChanges {
    /// Changes to a link with the cached link's direct inputs.
    pub fn new(cache: CacheUpdatePlan, files: Vec<ChangedInput>) -> Self {
        Self { cache, files, churn: None }
    }
}

/// How a link's direct inputs differ from the cached link's, in rustc's
/// codegen-unit objects alone. The cache's input manifest is rebuilt for
/// the new set when the patch commits.
pub struct Churn {
    /// The direct inputs now, in order.
    pub direct: Vec<String>,
    /// The codegen units the cached link had that this one lacks, by the
    /// paths the cache records.
    pub removed: Vec<String>,
    /// The codegen units the cached link lacked: changed inputs of `files`
    /// the cache has no note of.
    pub added: Vec<String>,
}

/// A format-specific early refusal before hashing a resized candidate.
/// Returning true only permits the normal proof; it never accepts a patch.
pub trait ResizeProof: Sync {
    /// Whether every resized loose Mach-O object must take a full link.
    fn fixed_objects(&self) -> bool {
        true
    }
    fn permits(&self, par: &bald_par::Par, path: &str, data: &[u8]) -> bool;
    /// Called once the cached link's command and output still hold, before
    /// any input is hashed: a backend may start what only a patch needs.
    fn output_proven(&self) {}
    /// Called after [`output_proven`](Self::output_proven), and still
    /// before any input is hashed, if one changed size: a patch that only
    /// copies bytes into place will refuse it, and a backend may start what
    /// only a larger patch needs.
    fn resized(&self) {}
}

/// A borrowed [`ResizeProof`].
#[derive(Clone, Copy)]
pub struct Resizes<'a>(pub &'a dyn ResizeProof);

impl Resizes<'_> {
    pub fn fixed_objects(self) -> bool {
        self.0.fixed_objects()
    }

    pub fn permits(self, par: &bald_par::Par, path: &str, data: &[u8]) -> bool {
        self.0.permits(par, path, data)
    }

    pub fn output_proven(self) {
        self.0.output_proven();
    }

    pub fn resized(self) {
        self.0.resized();
    }
}

/// An input whose bytes changed since the cached link.
pub struct ChangedInput {
    /// Where the input is now.
    pub path: String,
    /// Where the cached link read it.
    pub cache_path: String,
    /// Its bytes, which live for the rest of the process: a patch's
    /// parsed objects borrow them past the link.
    pub data: &'static [u8],
    pub content_hash: u64,
    /// Present when a stable file-handle read proved the timestamp.
    pub verified_time: Option<bald_input_name::NoteTime>,
    /// Raw file-handle identity for a later borrowed-byte publication check.
    pub read_time: Option<bald_input_name::NoteTime>,
    /// Newly added inputs have no record to update in place.
    pub fields: Option<bald_input_cache_patch::NoteFields>,
}

pub enum ForeignVerdict {
    Full(FastRelinkMiss),
    Null(NullUpdatePlan),
    Changed(ForeignChanges),
}
