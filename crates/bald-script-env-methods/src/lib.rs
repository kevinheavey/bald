//! The complete member list of `bald_script_env::Env`.
//!
//! `Env` has no defaulted members, so an adapter that implements it must
//! decide each one; [`BaseEnv`](bald_script_env::BaseEnv) carries the
//! defaults for environments that answer queries themselves. The probe
//! compares each answer directly with the wrapped environment's answer.

#[cfg(feature = "probe")]
pub mod probe;

/// Read-only members.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Query {
    Dot,
    Symbol,
    SymbolSection,
    SaneExpr,
    Defined,
    Section,
    SectionIdentity,
    SectionRef,
    SectionExists,
    SectionLma,
    Region,
    DataSegmentPageSize,
    RelroAdjustment,
    Defers,
    HeadersSize,
    MaxPageSize,
    CommonPageSize,
    SegmentStart,
    SectionAlign,
    RelroEnabled,
    Lld,
    DotSection,
    RegionOrigin,
    RegionLength,
    SymbolFromDot,
    SymbolProvenance,
    DotProvenance,
    SectionHasAt,
    SectionVmaProcessed,
    AssignmentName,
    SectionRefProcessed,
    AlignDot,
}

impl Query {
    pub const ALL: [Self; 32] = [
        Self::Dot,
        Self::Symbol,
        Self::SymbolSection,
        Self::SaneExpr,
        Self::Defined,
        Self::Section,
        Self::SectionIdentity,
        Self::SectionRef,
        Self::SectionExists,
        Self::SectionLma,
        Self::Region,
        Self::DataSegmentPageSize,
        Self::RelroAdjustment,
        Self::Defers,
        Self::HeadersSize,
        Self::MaxPageSize,
        Self::CommonPageSize,
        Self::SegmentStart,
        Self::SectionAlign,
        Self::RelroEnabled,
        Self::Lld,
        Self::DotSection,
        Self::RegionOrigin,
        Self::RegionLength,
        Self::SymbolFromDot,
        Self::SymbolProvenance,
        Self::DotProvenance,
        Self::SectionHasAt,
        Self::SectionVmaProcessed,
        Self::AssignmentName,
        Self::SectionRefProcessed,
        Self::AlignDot,
    ];

    /// The trait member this query calls.
    pub const fn member(self) -> &'static str {
        match self {
            Self::Dot => "dot",
            Self::AlignDot => "align_dot",
            Self::Symbol => "symbol",
            Self::SymbolSection => "symbol_section",
            Self::SaneExpr => "sane_expr",
            Self::Defined => "defined",
            Self::Section => "section",
            Self::SectionIdentity => "section_identity",
            Self::SectionRef => "section_ref",
            Self::SectionRefProcessed => "section_ref_processed",
            Self::SectionExists => "section_exists",
            Self::SectionLma => "section_lma",
            Self::SectionHasAt => "section_has_at",
            Self::SectionVmaProcessed => "section_vma_processed",
            Self::AssignmentName => "assignment_name",
            Self::Region => "region",
            Self::DataSegmentPageSize => "data_segment_page_size",
            Self::RelroAdjustment => "relro_adjustment",
            Self::Defers => "defers",
            Self::HeadersSize => "headers_size",
            Self::MaxPageSize => "max_page_size",
            Self::CommonPageSize => "common_page_size",
            Self::SegmentStart => "segment_start",
            Self::SectionAlign => "section_align",
            Self::RelroEnabled => "relro_enabled",
            Self::Lld => "lld",
            Self::DotSection => "dot_section",
            Self::RegionOrigin => "region_origin",
            Self::RegionLength => "region_length",
            Self::SymbolFromDot => "symbol_from_dot",
            Self::SymbolProvenance => "symbol_provenance",
            Self::DotProvenance => "dot_provenance",
        }
    }
}

/// Members with effects or transaction scope rather than a read value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Hook {
    EffectCheckpoint,
    NoteRelroEnd,
    NoteDataSegment,
    NoteAssert,
    NoteHeadersRead,
}

impl Hook {
    pub const ALL: [Self; 5] =
        [Self::EffectCheckpoint, Self::NoteRelroEnd, Self::NoteDataSegment, Self::NoteAssert, Self::NoteHeadersRead];

    pub const fn member(self) -> &'static str {
        match self {
            Self::EffectCheckpoint => "effect_checkpoint",
            Self::NoteRelroEnd => "note_relro_end",
            Self::NoteDataSegment => "note_data_segment",
            Self::NoteAssert => "note_assert",
            Self::NoteHeadersRead => "note_headers_read",
        }
    }
}
