//! Check the two selected unsafe methods through independent safe callers.
//! Retain a live byte slice and nonzero spare capacity across the moves.
use octets::{ByteSlice, ByteVec, fixed, read, round_trip, take};

fn array<const N: usize>(bytes: &[u8; N]) {
    let text = fixed(bytes);
    assert_eq!(text, std::str::from_utf8(bytes).ok());
    if let Some(text) = text {
        assert_eq!(text.as_ptr(), bytes.as_ptr());
    }
}

fn exercise(bytes: &[u8], show: bool) {
    let expected = std::str::from_utf8(bytes).ok();
    let view = read(bytes);
    assert_eq!(view, expected);
    let mut buffer = Vec::with_capacity(bytes.len() + 73);
    buffer.extend_from_slice(bytes);
    let room = buffer.capacity();
    let address = buffer.as_ptr();
    if show {
        let tail = bytes.last().copied();
        assert_eq!(buffer.pop_byte(), tail);
        if let Some(b) = tail {
            assert_eq!(buffer.as_slice(), &bytes[..bytes.len() - 1]);
            buffer.push_byte(b);
        }
        for x in [0, 127, 128, 255] {
            assert_eq!(round_trip(&mut buffer, x), Some(x));
            assert_eq!(buffer.as_slice(), bytes);
            buffer.push_byte(x);
            let slice = buffer.as_vec_mut().as_mut_slice().as_bytes_mut();
            assert_eq!(slice.as_ptr(), address);
            assert_eq!(slice[bytes.len()], x);
            slice[bytes.len()] ^= 0xff;
            assert_eq!(buffer.pop_byte(), Some(!x));
        }
        assert_eq!(buffer.as_slice(), bytes);
    }
    let result = take(buffer);
    let vec = match result {
        Ok(s) => {
            assert_eq!(Some(s.as_str()), expected);
            let shared = view.unwrap();
            assert_eq!(shared.as_ptr(), bytes.as_ptr());
            s.into_bytes()
        }
        Err(original) => {
            assert!(expected.is_none());
            original
        }
    };
    assert_eq!(vec.as_ptr(), address);
    assert_eq!(vec.capacity(), room);
    assert_eq!(vec.as_slice(), bytes);
    if show {
        println!("{} {}", expected.is_some(), vec.len());
    }
}

fn main() {
    array(b"");
    exercise(b"", true);
    for a in 0..=255u8 {
        array(&[a]);
        exercise(&[a], true);
        for b in 0..=255u8 {
            array(&[a, b]);
            exercise(&[a, b], true);
        }
    }
    for cp in 0..0x110000u32 {
        if let Some(c) = char::from_u32(cp) {
            let mut storage = [0u8; 4];
            let input = c.encode_utf8(&mut storage).as_bytes();
            exercise(input, false);
            for i in 1..input.len() {
                exercise(&input[..i], false);
            }
            array(&storage);
        }
    }
    for i in 0..257 {
        let mut data = [b'a'; 257];
        data[i] = 0xff;
        array(&data);
        exercise(&data, false);
    }
}
