//! Use the actual frame walker and exact-size decode expression. Each
//! serial iteration processes one frame or the full sequence of slices.
use std::hint::black_box;
use std::io::Read;

fn main() {
    let arg = |i| std::env::args().nth(i).unwrap();
    let mode = arg(1).parse::<u32>().unwrap();
    let rounds = arg(2).parse::<usize>().unwrap();
    let encoded = std::fs::read(arg(3)).unwrap();
    let plain = std::fs::read(arg(4)).unwrap();
    let size = plain.len();
    let mut storage = vec![0xa7u8; size + 2];
    let mut stream = Vec::new();
    let mut total = 0u64;
    for i in 0..rounds {
        let mut data = black_box(encoded.as_slice());
        let output = if mode == 0 {
            let buffer = &mut storage[1..size + 1];
            for bytes in buffer.chunks_mut(1 << 18) {
                let len = zstd_frame_len(data).unwrap();
                let (frame, rest) = data.split_at(len);
                assert!(bald_shard(frame, bytes));
                data = rest;
            }
            assert!(data.is_empty());
            &*buffer
        } else {
            assert_eq!(mode, 1);
            let mut dst = Vec::new();
            let decoder = ruzstd::decoding::StreamingDecoder::new(&mut data).unwrap();
            decoder.take(size as u64 + 1).read_to_end(&mut dst).unwrap();
            assert_eq!(dst.len(), size);
            stream = dst;
            stream.as_slice()
        };
        let index = (i * 131071 + 3) % size;
        total = total.wrapping_add(u64::from(black_box(output)[index]));
    }
    if mode == 0 {
        assert!(&storage[1..size + 1] == plain.as_slice());
        assert_eq!(storage[0], 0xa7);
        assert_eq!(storage[size + 1], 0xa7);
    } else {
        assert!(stream.as_slice() == plain.as_slice());
    }
    println!("{total}");
}
