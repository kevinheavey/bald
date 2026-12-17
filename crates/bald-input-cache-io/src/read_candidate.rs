use rustix::io::{Errno, read};

pub(super) fn read_candidate_bytes(file: &mut std::fs::File, expected: usize) -> Option<Vec<u8>> {
    // The kernel initializes the spare capacity. rustix extends the vector
    // by exactly the bytes read, without first zeroing the whole candidate.
    read_with(expected, |data| read(&mut *file, rustix::buffer::spare_capacity(data)))
}

pub(super) fn read_with(
    expected: usize,
    mut append: impl FnMut(&mut Vec<u8>) -> rustix::io::Result<usize>,
) -> Option<Vec<u8>> {
    let mut data = Vec::with_capacity(expected);
    while data.len() < expected {
        match append(&mut data) {
            Ok(0) => return None,
            Ok(_) | Err(Errno::INTR) => {}
            Err(_) => return None,
        }
    }
    (data.len() == expected).then_some(data)
}
