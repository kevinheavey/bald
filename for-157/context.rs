pub trait Context<T> {
    fn context(self, text: &str) -> Result<T, String>;
}

impl<T> Context<T> for Option<T> {
    fn context(self, text: &str) -> Result<T, String> {
        self.ok_or_else(|| text.to_string())
    }
}

/// The option holds a number.
pub fn number(bytes: &[u8]) -> Result<u8, String> {
    bytes.first().copied().context("empty")
}

/// The option holds a writable borrow, which has to come back.
pub fn first(bytes: &mut [u8]) -> Result<&mut u8, String> {
    bytes.get_mut(0).context("empty")
}
