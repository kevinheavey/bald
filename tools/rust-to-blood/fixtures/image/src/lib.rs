//! An image that writers index by file offset, and what is appended with many threads.
use bald_parallel_write::image::ImageMut;
use std::ops::{IndexMut, Range};

struct Writer<'a, 'b> {
    out: &'a mut ImageMut<'b>,
    at: usize,
}

impl Writer<'_, '_> {
    fn word(&mut self, x: u32) {
        self.out[self.at..self.at + 4].copy_from_slice(&x.to_le_bytes());
        self.at += 4;
    }
}

fn double(image: &mut ImageMut<'_>, at: usize) -> u8 {
    let old = image[at];
    image[at] *= 2;
    image[at] += 1;
    old
}

fn moved(image: &mut ImageMut<'_>, from: Range<usize>, to: usize) -> usize {
    let kept = image[from.clone()].to_vec();
    image[to..to + kept.len()].copy_from_slice(&kept);
    image[from].fill(0);
    image.len()
}

fn tried(image: &mut ImageMut<'_>, range: Range<usize>) -> Option<u8> {
    image.get_mut(range.clone())?.reverse();
    image.get(range)?.first().copied()
}

/// For lists and images.
fn zeroed(out: &mut impl IndexMut<Range<usize>, Output = [u8]>, range: Range<usize>) {
    out[range].fill(0);
}

/// What lets several write at once is raw memory.
fn parts(image: &mut ImageMut<'_>) -> usize {
    image.shared().len()
}

fn appended(par: &bald_par::Par, bytes: &[u8]) -> Vec<u8> {
    let mut out = vec![1, 2];
    bald_parallel_write::append_bytes(par, &mut out, bytes);
    out
}

fn next(at: &mut usize) -> usize {
    *at += 1;
    *at
}

/// Both ends come from calls, and an index is looked at after the new value.
fn stepped(image: &mut ImageMut<'_>, at: &mut usize) -> usize {
    image[next(at)..next(at) + 1].fill(8);
    let read = image[next(at)..next(at)].len();
    image[next(at)] = next(at) as u8;
    read
}

fn big(x: u8) -> u8 {
    assert!(x < 9, "{x} is too big");
    x
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn writes() {
        let mut bytes = vec![7; 10];
        let mut image = ImageMut::new(&mut bytes);
        let mut writer = Writer { out: &mut image, at: 1 };
        writer.word(0x0403_0201);
        writer.word(5);
        assert_eq!(double(&mut image, 2), 2);
        assert_eq!(moved(&mut image, 1..4, 6), 10);
        assert_eq!(bytes, [7, 0, 0, 0, 4, 5, 1, 5, 3, 7]);
        zeroed(&mut ImageMut::new(&mut bytes[4..]), 1..3);
        zeroed(&mut bytes, 0..1);
        assert_eq!(bytes, [0, 0, 0, 0, 4, 0, 0, 5, 3, 7]);
    }

    #[test]
    fn asks() {
        let mut bytes = [1, 2, 3];
        let image = &mut ImageMut::new(&mut bytes);
        assert_eq!((tried(image, 0..2), tried(image, 1..4), tried(image, 3..3)), (Some(2), None, None));
        #[expect(clippy::reversed_empty_ranges)]
        let turned = 2..1;
        assert!(image.get(turned).is_none() && image.get(3..3).is_some());
        assert!(!image.is_empty());
        assert_eq!(bytes, [2, 1, 3]);
    }

    #[test]
    fn empty() {
        let mut image = ImageMut::new(&mut []);
        assert!(image.is_empty() && image.len() == 0);
        assert!(image.get(0..0).is_some() && image.get_mut(0..1).is_none());
        assert_eq!(image[0..0].len(), 0);
    }

    #[test]
    #[should_panic(expected = "range 2..5 out of bounds of an image of 4 bytes")]
    fn past_the_end() {
        ImageMut::new(&mut [0; 4])[2..5].fill(1);
    }

    #[test]
    #[should_panic(expected = "range 3..2 out of bounds of an image of 4 bytes")]
    fn turned() {
        let (low, high) = (3, 2);
        let mut bytes = [0; 4];
        let image = ImageMut::new(&mut bytes);
        assert_eq!(image[low..high].len(), 9);
    }

    #[test]
    #[should_panic(expected = "range 4..5 out of bounds of an image of 4 bytes")]
    fn one_past_the_end() {
        ImageMut::new(&mut [0; 4])[4] = 1;
    }

    #[test]
    fn steps() {
        let (mut bytes, mut at) = ([0; 9], 0);
        assert_eq!(stepped(&mut ImageMut::new(&mut bytes), &mut at), 1);
        assert_eq!((bytes, at), ([0, 8, 8, 0, 0, 0, 5, 0, 0], 6));
    }

    #[test]
    #[should_panic(expected = "9 is too big")]
    fn value_before_index() {
        ImageMut::new(&mut [0; 4])[7] = big(9);
    }

    #[test]
    #[should_panic(expected = "range 7..8 out of bounds of an image of 4 bytes")]
    fn index_before_value() {
        ImageMut::new(&mut [0; 4])[7..8].fill(big(9));
    }

    #[test]
    #[should_panic(expected = "9 is too big")]
    fn value_before_changed_index() {
        let mut bytes = [0; 4];
        let image = &mut ImageMut::new(&mut bytes);
        image[7] |= big(9);
    }

    #[test]
    #[should_panic(expected = "range 18446744073709551615..18446744073709551615 out of bounds of an image of 1 bytes")]
    fn the_last_index() {
        assert_eq!(ImageMut::new(&mut [0])[usize::MAX], 0);
    }

    #[test]
    fn shares() {
        assert_eq!(parts(&mut ImageMut::new(&mut [1, 2])), 2);
    }

    #[test]
    fn appends() {
        let out = bald_test_support_par::par(|par| appended(par, &[3, 4]));
        assert_eq!(out, [1, 2, 3, 4]);
    }
}
