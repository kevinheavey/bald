use bald_args_state::pe_sizes::SizeErrors;

pub(super) enum Conflict {
    Relocation,
    Ordering,
}

pub(super) enum Report {
    Single(anyhow::Error),
    RelocationThen(anyhow::Error),
}

const RELOCATION: &str = "/FIXED must not be specified with /DYNAMICBASE";
const ORDERING: &str = "/order and /call-graph-order-file may not be used together";

impl Conflict {
    #[cold]
    pub(super) fn report(self, sizes: &mut SizeErrors, limit: usize, mingw: bool) -> Report {
        match (self, sizes.finish()) {
            (Self::Relocation, Ok(())) => Report::Single(anyhow::Error::msg(RELOCATION)),
            (Self::Ordering, Ok(())) => Report::Single(anyhow::Error::msg(ORDERING)),
            (Self::Ordering, Err(error)) => Report::Single(error),
            (Self::Relocation, Err(_)) if limit == 1 => {
                let hint = if mingw {
                    "too many errors emitted, stopping now (use --error-limit=0 to see all errors)"
                } else {
                    "too many errors emitted, stopping now (use /errorlimit:0 to see all errors)"
                };
                Report::RelocationThen(anyhow::Error::msg(hint))
            }
            (Self::Relocation, Err(error)) => Report::RelocationThen(error),
        }
    }

    #[cold]
    pub(super) fn error(self, state: &mut bald_args_state::ParseState<'_>) -> anyhow::Error {
        match self.report(&mut state.pe_size_errors, state.diagnostics.error_limit, state.pe.lld_mingw) {
            Report::Single(error) => error,
            Report::RelocationThen(error) => anyhow::anyhow!("{RELOCATION}\n{error}"),
        }
    }
}
