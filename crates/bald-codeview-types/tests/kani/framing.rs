pub type Result<T> = std::result::Result<T, ()>;

pub trait Context<T> {
    fn context(self, message: &str) -> Result<T>;
}
impl<T> Context<T> for Option<T> {
    fn context(self, _: &str) -> Result<T> {
        self.ok_or(())
    }
}
impl<T, E> Context<T> for std::result::Result<T, E> {
    fn context(self, _: &str) -> Result<T> {
        self.map_err(|_| ())
    }
}
macro_rules! ensure {
    ($condition:expr,$message:literal) => {
        if !$condition {
            return Err(());
        }
    };
}
fn u16_at(bytes: &[u8], at: usize) -> Result<u16> {
    Ok(u16::from_le_bytes(*bytes.get(at..).and_then(<[u8]>::first_chunk).ok_or(())?))
}
pub fn u32_at(bytes: &[u8], at: usize) -> Result<u32> {
    Ok(u32::from_le_bytes(*bytes.get(at..).and_then(<[u8]>::first_chunk).ok_or(())?))
}
include!("../../src/record_iter.rs");
