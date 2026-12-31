// Public test entry point for the unmodified private Mapping implementation.
mod mapping;

pub struct Image(mapping::Mapping);

impl Image {
    pub fn new(head: &[u8], offset: usize, data: &[u8]) -> Option<Self> {
        mapping::Mapping::new(head, offset, data).map(Self)
    }

    pub fn bytes(&self) -> &[u8] {
        self.0.bytes()
    }
}
