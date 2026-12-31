// All three executables take the same file description from the harness.
// No file writes are permitted during the lifetime of either view.
use mapped_view::Image;
use memmap2::{MmapOptions, RemapOptions};
use std::hint::black_box;

const PAGE: usize = 4096;

fn byte(i: usize) -> u8 {
    ((i * 31 + 13) % 251) as u8
}

fn check(bytes: &[u8], offset: usize, length: usize, head: &[u8]) {
    assert_eq!(bytes.len(), offset + length);
    assert_eq!(bytes.as_ptr().addr() % PAGE, 0);
    for (i, &b) in bytes.iter().enumerate() {
        let expected = if i < head.len() {
            head[i]
        } else if i < offset {
            0
        } else {
            byte(i - offset)
        };
        assert_eq!(b, expected);
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let mode = args.next().unwrap();
    let fd = args.next().unwrap().parse::<i32>().unwrap();
    let len = args.next().unwrap().parse::<usize>().unwrap();
    let offset = args.next().unwrap().parse::<usize>().unwrap();
    let rounds = args.next().unwrap().parse::<usize>().unwrap();
    assert!(len > 0 && offset >= PAGE && offset.is_multiple_of(PAGE));
    let mut opts = MmapOptions::new();
    opts.len(len + PAGE);
    // SAFETY: the stable backing file covers both extents. Only shrink
    // before borrowing any bytes, and keep the source alive until mapped.
    let mut file = unsafe { if mode == "private" { opts.map_copy_read_only(fd) } else { opts.map(fd) } }.unwrap();
    let source = file.as_ptr().addr();
    let resized = unsafe { file.remap(len, RemapOptions::new()) };
    assert_eq!(file.as_ptr().addr(), source);
    if mode == "resize_error" {
        assert_eq!(resized.unwrap_err().raw_os_error(), Some(14));
        assert_eq!(file.len(), len + PAGE);
        assert_eq!(file[len + PAGE - 1], byte(len + PAGE - 1));
        drop(file);
        println!("ok");
        return;
    }
    resized.unwrap();
    let data: &[u8] = file.as_ref();
    assert_eq!(data.len(), len);
    let head = [0xadu8; 79];
    if mode == "measure" {
        for _ in 0..rounds {
            let image = Image::new(black_box(&head), offset, black_box(data)).unwrap();
            let bytes = black_box(image.bytes());
            assert_eq!(bytes.len(), len + offset);
            assert_eq!(bytes[0], 0xad);
            assert_eq!(bytes[offset], byte(0));
            assert_eq!(bytes[bytes.len() - 1], byte(len - 1));
            drop(black_box(image));
        }
        drop(file);
        println!("{rounds}");
        return;
    }
    // These must be rejected before the first reservation.
    assert!(Image::new(&head, offset, &[]).is_none());
    assert!(Image::new(&head, 0, data).is_none());
    assert!(Image::new(&head, offset - 1, data).is_none());
    if len > 1 {
        assert!(Image::new(&head, offset, &data[1..]).is_none());
    }
    if len >= PAGE {
        assert!(Image::new(&head, usize::MAX - (PAGE - 1), data).is_none());
    }

    let image = Image::new(&head, offset, data);
    assert_eq!(image.is_some(), mode == "shared");
    if let Some(ref view) = image {
        let bytes = view.bytes();
        assert_ne!(bytes.as_ptr().addr() + offset, data.as_ptr().addr());
        check(bytes, offset, len, &head);
    }
    for (i, &b) in data.iter().enumerate() {
        assert_eq!(b, byte(i));
    }
    // The alias owns a separate range and stays valid after this unmap.
    drop(file);
    if let Some(view) = image {
        check(view.bytes(), offset, len, &head);
    }
    println!("ok");
}
