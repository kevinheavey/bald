fn put(file: &mut [u8], at: usize, value: u8) -> bool {
    if at < file.len() {
        file[at] = value;
        true
    } else {
        false
    }
}

/// The closure writes through the slice that it captures and gives it back.
pub fn store(file: &mut [u8], field: Option<(usize, u8)>) -> bool {
    field.is_some_and(|(at, value)| put(file, at, value))
}

/// The slice is used again afterwards.
pub fn store_or_mark(file: &mut [u8], field: Option<(usize, u8)>) {
    if !field.is_some_and(|(at, value)| put(file, at, value)) {
        put(file, 0, 1);
    }
}
