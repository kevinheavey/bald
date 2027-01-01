//! The types of an image that a patch changes.
use crate::types::InputTypes;
use hashbrown::HashMap;

/// An image's types, and those that a patch adds after them.
pub struct OutputTypes<'i> {
    image: &'i InputTypes,
    /// The image's types by [`InputTypes::outline`], each list in order.
    known: HashMap<(&'i [u8], usize), Vec<u32>>,
    /// The types added, in order, and where each is.
    added: Vec<Vec<u8>>,
    places: HashMap<Vec<u8>, usize>,
}

impl<'i> OutputTypes<'i> {
    pub fn new(image: &'i InputTypes) -> Self {
        Self { image, known: HashMap::new(), added: Vec::new(), places: HashMap::new() }
    }

    /// The output type of an input's type `ty`, of its `types`: one of the image's, or one
    /// added after them.
    pub fn index(&mut self, types: &InputTypes, ty: u32) -> Result<u32, String> {
        if self.known.is_empty() {
            for t in 0..self.image.len() as u32 {
                self.known.entry(self.image.outline(t).ok_or("the image lacks a type")?).or_default().push(t);
            }
        }
        let alike = types.outline(ty).and_then(|outline| self.known.get(&outline));
        if let Some(&t) = alike.into_iter().flatten().find(|&&t| types.equivalent(ty, self.image, t)) {
            return Ok(t);
        }
        let shape = types.plain(ty).ok_or("a function needs a new type of a kind not re-placed")?;
        let at = *self.places.entry_ref(shape).or_insert_with(|| {
            self.added.push(shape.to_vec());
            self.added.len() - 1
        });
        Ok((self.image.len() + at) as u32)
    }

    /// The types added, in order.
    pub fn added(&self) -> &[Vec<u8>] {
        &self.added
    }
}

#[test]
fn types_are_the_images_first_then_added_once() {
    let read = |bytes: &[u8]| {
        let mut types = InputTypes::default();
        types.read(bytes).unwrap();
        types
    };
    // () -> (), (i32) -> (), and the first again.
    let image = read(&[3, 0x60, 0, 0, 0x60, 1, 0x7f, 0, 0x60, 0, 0]);
    // (i64) -> (), (i32) -> (), () -> (), (f32) -> ().
    let input = read(&[4, 0x60, 1, 0x7e, 0, 0x60, 1, 0x7f, 0, 0x60, 0, 0, 0x60, 1, 0x7d, 0]);
    let mut output = OutputTypes::new(&image);
    assert_eq!([3, 1, 0, 2, 3, 0].map(|ty| output.index(&input, ty).unwrap()), [3, 1, 4, 0, 3, 4]);
    assert_eq!(output.added(), [[0x60, 1, 0x7d, 0], [0x60, 1, 0x7e, 0]]);
}
