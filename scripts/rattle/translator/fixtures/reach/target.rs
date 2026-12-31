pub struct Error(Box<dyn core::error::Error + Send + Sync>);

impl core::ops::Deref for Error {
    type Target = dyn core::error::Error + Send + Sync + 'static;
    fn deref(&self) -> &Self::Target {
        &*self.0
    }
}
