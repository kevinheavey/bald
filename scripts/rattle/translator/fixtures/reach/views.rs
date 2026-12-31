// Borrowed trait-object views keep the data pointer and vtable together.
pub struct Error(Box<dyn core::error::Error + Send + Sync>);

impl Error {
    pub fn view(&self) -> &(dyn core::error::Error + Send + Sync + 'static) {
        &*self.0
    }
    pub fn view_mut(&mut self) -> &mut (dyn core::error::Error + Send + Sync + 'static) {
        &mut *self.0
    }
}
