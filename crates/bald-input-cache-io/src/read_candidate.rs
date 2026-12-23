use rustix::io::{Errno, read};

pub(super) fn read_candidate_bytes(file: &mut std::fs::File, expected: usize) -> Option<Vec<u8>> {
    // The kernel initializes the spare capacity. rustix extends the vector
    // by exactly the bytes read, without first zeroing the whole candidate.
    read_with(expected, |mut data| {
        let count = read(&mut *file, rustix::buffer::spare_capacity(&mut data));
        (count, data)
    })
}

/// Read exactly `expected` bytes. `append` adds what one call reads to the vector.
pub(super) fn read_with(
    expected: usize,
    mut append: impl FnMut(Vec<u8>) -> (rustix::io::Result<usize>, Vec<u8>),
) -> Option<Vec<u8>> {
    let mut data = Vec::with_capacity(expected);
    while data.len() < expected {
        let (count, more) = append(data);
        data = more;
        match count {
            Ok(0) => return None,
            Ok(_) => {}
            Err(error) if error == Errno::INTR => {}
            Err(_) => return None,
        }
    }
    (data.len() == expected).then_some(data)
}
