use super::{ParseAction, PrintRequest};

impl ParseAction {
    /// Handle normalized help and version flags. GNU replies immediately.
    /// In LLD mode a deferred help request has priority over version.
    #[inline]
    pub fn information(arg: &str, lld: bool, short: &mut bool, deferred: &mut Option<PrintRequest>) -> Self {
        match arg {
            "--version" if lld => {
                if deferred.is_none() {
                    *deferred = Some(PrintRequest::Version);
                }
            }
            "--version" => return Self::Print(PrintRequest::Version),
            "--help" if lld => *deferred = Some(PrintRequest::Help),
            "--help" => return Self::Print(PrintRequest::Help),
            "-v" | "-V" => *short = true,
            _ => return Self::Unrecognized,
        }
        Self::Handled
    }
}
