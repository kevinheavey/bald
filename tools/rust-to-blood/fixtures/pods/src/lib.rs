//! Records as bytes, by `bytemuck`.
use bytemuck::{Pod, Zeroable};

#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable, Debug, PartialEq)]
pub struct Head {
    pub magic: u32,
    pub cpu: i32,
    pub name: [u8; 8],
    pub at: Off,
    pub parts: [u16; 2],
    pub last: i8,
    pub pad: [u8; 3],
}

#[repr(transparent)]
#[derive(Clone, Copy, Pod, Zeroable, Debug, PartialEq, Default)]
pub struct Off(pub u64);

fn pod<T: Pod>(bytes: &[u8], at: usize) -> Option<T> {
    let end = at.checked_add(size_of::<T>())?;
    Some(bytemuck::pod_read_unaligned(bytes.get(at..end)?))
}

const HEAD: Head = Head {
    magic: 0xfeed_facf,
    cpu: -2,
    name: *b"abcdefgh",
    at: Off(0x0102_0304_0506_0708),
    parts: [1, 0x8000],
    last: -1,
    pad: [0, 1, 2],
};

#[test]
fn there_and_back() {
    let mut file = vec![9; 3];
    file.extend_from_slice(bytemuck::bytes_of(&HEAD));
    assert_eq!(file.len(), 35);
    assert_eq!(file[3..15], [0xcf, 0xfa, 0xed, 0xfe, 0xfe, 0xff, 0xff, 0xff, b'a', b'b', b'c', b'd']);
    assert_eq!(file[19..], [8, 7, 6, 5, 4, 3, 2, 1, 1, 0, 0, 0x80, 0xff, 0, 1, 2]);
    assert_eq!(pod::<Head>(&file, 3), Some(HEAD));
    assert_eq!(pod::<Head>(&file, 4), None);
    assert_eq!((pod::<u16>(&file, 0), pod::<[i16; 2]>(&file, 7), pod::<u64>(&file, 19)), (Some(0x0909), Some([-2, -1]), Some(HEAD.at.0)));
}

#[test]
fn slices() {
    let words = [1u32, 0x0203_0405];
    assert_eq!(bytemuck::cast_slice::<u32, u8>(&words), [1, 0, 0, 0, 5, 4, 3, 2]);
    let list = vec![Off(1), Off(2)];
    let mut out = vec![0u8; 16];
    out[..].copy_from_slice(bytemuck::cast_slice(&list));
    assert_eq!((out[0], out[8], out.iter().map(|&b| usize::from(b)).sum::<usize>()), (1, 2, 3));
    let pairs: &[[u8; 2]] = bytemuck::cast_slice(&out[..4]);
    assert_eq!(pairs, [[1, 0], [0, 0]]);
}

#[test]
#[should_panic(expected = "pod_read_unaligned>SizeMismatch")]
fn another_size() {
    let _: u32 = bytemuck::pod_read_unaligned(&[1, 2]);
}

#[test]
#[should_panic(expected = "cast_slice>OutputSliceWouldHaveSlop")]
fn a_rest() {
    assert_eq!(bytemuck::cast_slice::<u8, [u8; 2]>(&[1, 2, 3]).len(), 1);
}
