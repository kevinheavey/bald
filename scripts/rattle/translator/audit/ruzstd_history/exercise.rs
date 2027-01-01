pub fn exercise(
    bytes: Vec<u8>,
    head: usize,
    tail: usize,
    dict: Vec<u8>,
    count: u64,
    window: usize,
    steps: &[(u8, usize, usize)],
    answers: &mut Vec<u8>,
) {
    use alloc::string::ToString;
    let capacity = bytes.len();
    assert!(head < capacity && tail < capacity);
    let mut history = DecodeBuffer::new(window);
    history.buffer = RingBuffer::from_fixture(bytes, head, tail);
    history.dict_content = dict;
    history.total_output_counter = count;
    for &(op, arg, n) in steps {
        let live = history.buffer.len();
        assert!(n <= history.buffer.free());
        assert!(history.total_output_counter <= u64::MAX - n as u64);
        let result = if op == 0 {
            assert!(arg <= live && n <= live - arg);
            unsafe { history.buffer.extend_from_within_unchecked(arg, n) };
            Ok(())
        } else {
            assert!(op == 1 && arg > 0);
            history.repeat(arg, n)
        };
        let (code, a, b, message) = match result {
            Ok(()) => (0u8, 0, 0, alloc::string::String::new()),
            Err(err) => {
                let message = err.to_string();
                match err {
                    DecodeBufferError::NotEnoughBytesInDictionary { got, need } => (1, got, need, message),
                    DecodeBufferError::OffsetTooBig { offset, buf_len } => (2, offset, buf_len, message),
                }
            }
        };
        let (tail, raw) = history.buffer.snapshot(capacity);
        answers.push(code);
        answers.extend_from_slice(&(a as u32).to_le_bytes());
        answers.extend_from_slice(&(b as u32).to_le_bytes());
        answers.extend_from_slice(&history.total_output_counter.to_le_bytes());
        answers.extend_from_slice(&(tail as u32).to_le_bytes());
        answers.extend_from_slice(&(message.len() as u32).to_le_bytes());
        answers.extend_from_slice(message.as_bytes());
        answers.extend_from_slice(raw);
    }
}
