// Test access appended to the private Window module in a disposable copy.
// The allocation remains alive and unaliased until the last window read.
pub fn exercise(
    mut area: Vec<u8>,
    size: usize,
    have: usize,
    next: usize,
    mut checksum: u32,
    steps: &[(u8, u8, &[u8])],
    answers: &mut Vec<u8>,
) {
    assert!(size <= 32768 && area.len() >= size + 64);
    assert!(next <= have && have <= size && (have == size || next == have) && (size == 0 || next < size));
    let mut window = unsafe { Window::from_padded_raw_parts(area.as_mut_ptr(), area.len(), size) };
    window.next = next;
    window.have = have;
    let mut crc = Crc32Fold::new();
    assert!(crate::cpu_features::is_enabled_avx2_and_bmi2());
    for &(op, alignment, bytes) in steps {
        let mut space = vec![0x8e; bytes.len() + 64];
        let begin = alignment as usize + 32 - (space.as_ptr().addr() & 31);
        let slice = &mut space[begin..][..bytes.len()];
        slice.copy_from_slice(bytes);
        assert_eq!(slice.as_ptr().addr() & 31, alignment as usize);
        if op == 3 {
            window.clear();
        } else {
            assert!(op <= 2);
            window.extend(slice, i32::from(op == 2), op != 0, &mut checksum, &mut crc);
            if op == 2 {
                answers.extend_from_slice(&crc.finish().to_le_bytes());
            }
        }
        answers.extend_from_slice(&checksum.to_le_bytes());
        answers.extend_from_slice(&(window.have as u32).to_le_bytes());
        answers.extend_from_slice(&(window.next as u32).to_le_bytes());
        answers.extend_from_slice(window.buf.as_slice());
        assert_eq!(&*slice, bytes);
        assert_eq!(space[begin - 1], 0x8e);
        assert_eq!(space[begin + bytes.len()], 0x8e);
    }
}
