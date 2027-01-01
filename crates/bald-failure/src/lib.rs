//! Why a step that yields nothing did not succeed.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    /// The input breaks its format, or uses a form that is not understood.
    Malformed,
    /// A value or table is larger than its field, buffer or limit.
    DoesNotFit,
    /// The step may be possible, but nothing shows that it is safe.
    Unproven,
    /// The system refused to read or write a file.
    Io,
}

/// What a step that yields nothing returns.
pub type Done = Result<(), Failure>;
