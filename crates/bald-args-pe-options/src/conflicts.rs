use bald_args_state::pe_sizes::SizeErrors;

pub(super) enum Conflict {
    Relocation,
    Ordering,
}

impl Conflict {
    #[cold]
    pub(super) fn report(self, sizes: &mut SizeErrors, limit: usize, mingw: bool) -> anyhow::Error {
        const RELOCATION: &str = "/FIXED must not be specified with /DYNAMICBASE";
        const ORDERING: &str = "/order and /call-graph-order-file may not be used together";
        match (self, sizes.finish()) {
            (Self::Relocation, Ok(())) => anyhow::Error::msg(RELOCATION),
            (Self::Ordering, Ok(())) => anyhow::Error::msg(ORDERING),
            (Self::Ordering, Err(error)) => error,
            (Self::Relocation, Err(_)) if limit == 1 => {
                let option = if mingw { "--error-limit=0" } else { "/errorlimit:0" };
                anyhow::anyhow!("{RELOCATION}\ntoo many errors emitted, stopping now (use {option} to see all errors)")
            }
            (Self::Relocation, Err(error)) => anyhow::anyhow!("{RELOCATION}\n{error}"),
        }
    }
}
