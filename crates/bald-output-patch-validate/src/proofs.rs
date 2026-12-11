//! Compare selective field restoration with replaying all original writes
//! onto the image. The oracle never intersects a write with the field.
use crate::{ValidatedRange, ValidatedWrite, original_field};

#[kani::proof]
#[kani::unwind(10)]
fn original_field_matches_eager_restoration() {
    let image: [u8; 24] = kani::any();
    let start = usize::from(kani::any::<u8>());
    let width = usize::from(kani::any::<u8>());
    kani::assume(matches!(width, 1 | 2 | 4 | 8));
    let range = start..start + width;
    let count: usize = kani::any();
    kani::assume(count <= 2);

    // code_writes validates the length, order and disjointness of originals.
    let repairs: [ValidatedWrite; 2] = std::array::from_fn(|_| {
        let start = usize::from(kani::any::<u8>());
        let len = usize::from(kani::any::<u8>());
        kani::assume((1..=8).contains(&len) && start + len <= image.len());
        ValidatedWrite { output: ValidatedRange { start, end: start + len }, bytes: kani::any() }
    });
    kani::assume(count < 2 || repairs[0].output.end <= repairs[1].output.start);
    let originals = &repairs[..count];

    let mut eager = image;
    for repair in originals {
        let destination = repair.output.as_range();
        eager[destination.clone()].copy_from_slice(&repair.bytes[..destination.len()]);
    }
    let mut scratch = [0; 8];
    let actual = original_field(&image, range.clone(), originals, &mut scratch);
    assert_eq!(actual, eager.get(range.clone()));
    kani::cover!(count == 0 && actual.is_some(), "direct read with no repairs");
    kani::cover!(
        count == 2
            && repairs[0].output.start < range.start
            && range.start < repairs[0].output.end
            && repairs[1].output.start < range.end
            && range.end < repairs[1].output.end,
        "both ends of the field are partially repaired"
    );
}

// Build a typed input to downstream writer proofs. The array widths ensure
// the absolute relocation occupies the first eight of the twelve input bytes.
impl<'a> crate::ValidatedWindowPatch<'a> {
    pub fn fixed_absolute_for_proof(input: &'a [u8; 12], start: usize, image: &[u8]) -> Self {
        use bald_input_patch_spans::{PatchWindow, union::WindowView};

        let end = start.checked_add(input.len()).unwrap();
        assert!(end <= image.len());
        let output = ValidatedRange { start, end };
        Self { output, input, windows: WindowView::Explicit(&[PatchWindow { start: 0, end: 8 }]), slot: output }
    }
}
