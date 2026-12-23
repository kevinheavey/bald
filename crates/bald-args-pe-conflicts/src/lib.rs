//! Which of lld-link's conflicting COFF options and malformed size operands
//! it reports, and in what order, under the selected error limit.
use bald_args_state::pe_sizes::SizeErrors;

pub enum Conflict {
    Relocation,
    Ordering,
}

pub enum Detail {
    Text(&'static str),
    Size(anyhow::Error),
}

pub enum Report {
    Single(Detail),
    RelocationThen(Detail),
}

impl From<Detail> for anyhow::Error {
    fn from(detail: Detail) -> Self {
        match detail {
            Detail::Text(text) => Self::msg(text),
            Detail::Size(error) => error,
        }
    }
}

const RELOCATION: &str = "/FIXED must not be specified with /DYNAMICBASE";
const ORDERING: &str = "/order and /call-graph-order-file may not be used together";

impl Conflict {
    #[cold]
    pub fn report(self, sizes: &mut SizeErrors, limit: usize, mingw: bool) -> Report {
        match (self, sizes.finish()) {
            (Self::Relocation, Ok(())) => Report::Single(Detail::Text(RELOCATION)),
            (Self::Ordering, Ok(())) => Report::Single(Detail::Text(ORDERING)),
            (Self::Ordering, Err(error)) => Report::Single(Detail::Size(error)),
            (Self::Relocation, Err(_)) if limit == 1 => {
                let hint = if mingw {
                    "too many errors emitted, stopping now (use --error-limit=0 to see all errors)"
                } else {
                    "too many errors emitted, stopping now (use /errorlimit:0 to see all errors)"
                };
                Report::RelocationThen(Detail::Text(hint))
            }
            (Self::Relocation, Err(error)) => Report::RelocationThen(Detail::Size(error)),
        }
    }

    #[cold]
    pub fn error(self, state: &mut bald_args_state::ParseState<'_>) -> anyhow::Error {
        match self.report(&mut state.pe_size_errors, state.diagnostics.args.error_limit, state.pe.lld_mingw) {
            Report::Single(detail) => detail.into(),
            Report::RelocationThen(detail) => anyhow::anyhow!("{RELOCATION}\n{}", anyhow::Error::from(detail)),
        }
    }
}
