type Result<T> = std::result::Result<T, &'static str>;

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub(super) struct Handlers {
    pub indirect: bool,
    pub field: u8,
    pub personality: u64,
    pub lsda: u64,
}

pub(super) fn pointer(base: Option<u64>, at: usize, value: u32, relative: bool) -> Result<u64> {
    match base {
        None if value != 0 => Err("expected zero in exception reference before relocation"),
        Some(addr) if relative => addr
            .checked_add(at as u64)
            .and_then(|v| v.checked_add_signed(value as i32 as i64))
            .ok_or("exception reference overflow"),
        _ => Ok(value.into()),
    }
}
