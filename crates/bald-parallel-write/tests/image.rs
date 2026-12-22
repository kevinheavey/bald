use bald_parallel_write::SharedMut;
use bald_parallel_write::image::ImageMut;

#[test]
fn accesses_are_bounded() {
    let mut bytes = [1, 2, 3, 4];
    let mut image = ImageMut::new(&mut bytes);
    assert_eq!((image.len(), image.is_empty()), (4, false));
    assert_eq!(image.get(1..3), Some(&[2, 3][..]));
    assert_eq!(image.get(4..4), Some(&[][..]));
    assert_eq!(image.get(3..5), None);
    assert_eq!(image.get_mut(5..5), None);
    #[expect(clippy::reversed_empty_ranges)]
    let reversed = 3..2;
    assert_eq!(image.get(reversed), None);
    image[1..3].copy_from_slice(&[7, 8]);
    image[3] = image[0];
    assert_eq!(bytes, [1, 7, 8, 1]);
}

#[test]
#[should_panic(expected = "out of bounds of an image of 4 bytes")]
fn indexing_past_the_end_panics() {
    ImageMut::new(&mut [0; 4])[4] = 1;
}

/// Under Miri this fails if a handle borrows more than the bytes accessed.
#[test]
fn concurrent_writers_interleave_disjoint_ranges() {
    const WRITERS: usize = 3;
    const ROUNDS: usize = 40;
    let mut bytes = vec![0u8; WRITERS * ROUNDS * 4];
    let view = SharedMut::new(&mut bytes);
    std::thread::scope(|scope| {
        for writer in 0..WRITERS {
            scope.spawn(move || {
                // SAFETY: each writer accesses only every third word.
                let mut image = unsafe { ImageMut::from_shared(view) };
                for round in 0..ROUNDS {
                    let at = (round * WRITERS + writer) * 4;
                    image[at..at + 4].fill(writer as u8);
                    std::thread::yield_now();
                    let first = image[at];
                    image[at + 3] = first + 10;
                }
            });
        }
    });
    for (index, word) in bytes.as_chunks::<4>().0.iter().enumerate() {
        let writer = (index % WRITERS) as u8;
        assert_eq!(*word, [writer, writer, writer, writer + 10]);
    }
}
