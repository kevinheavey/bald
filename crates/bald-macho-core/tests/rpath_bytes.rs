#![cfg(kani)]

pub fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("a path of at most 16 bytes fits in a load command")
}

#[kani::proof]
#[kani::stub(std::fmt::format, unexpected_format)]
#[kani::unwind(10)]
fn rpath_reservation_and_writer_agree_at_every_byte_and_alignment() {
    let path: [u8; 16] = kani::any();
    let len = usize::from(kani::any::<u8>() % 17);
    let expected_size = ((13 + len).div_ceil(8)) * 8;
    let size = bald_macho_core::command_string_size::<12>(len, "rpath").unwrap_or_else(|error| {
        std::mem::forget(error);
        panic!("a small runtime path was rejected");
    });
    assert_eq!(size as usize, expected_size);
    let mut buffer = [0xa5u8; 40];
    let start = 4;
    let mut end = start;
    bald_macho_core::put_rpath(&mut buffer, &mut end, &path[..len]);
    assert_eq!(end, start + expected_size);
    let index = usize::from(kani::any::<u8>() % 40);
    let expected = match index.checked_sub(start) {
        None => 0xa5,
        Some(offset) => match offset {
            0 => 0x1c,
            3 => 0x80,
            4 => expected_size as u8,
            8 => 12,
            0..12 => 0,
            _ if offset < 12 + len => path[offset - 12],
            _ if offset < expected_size => 0,
            _ => 0xa5,
        },
    };
    assert_eq!(buffer[index], expected);
    kani::cover!(len == 0 && index == start + 12);
    kani::cover!(len == 16 && index == end);
}
