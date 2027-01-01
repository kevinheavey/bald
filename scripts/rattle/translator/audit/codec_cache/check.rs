fn inspect(out: &mut Vec<u8>, minimum: usize, record: &[u8], n: usize, pos: usize, room: usize) {
    out.extend_from_slice(&records::announced(n, record, minimum).to_le_bytes());
    let (tag, next, start, size) = records::part(n, record, pos, room);
    out.push(tag);
    for field in [next, start, size] {
        out.extend_from_slice(&field.to_le_bytes());
    }
}

fn compare(out: &mut Vec<u8>, mode: u8, minimum: usize, record: &[u8], source: &[u8], actual: Option<Vec<u8>>) {
    let len = records::announced(source.len(), record, minimum);
    if len == usize::MAX {
        assert!(actual.is_none());
        if mode == 1 {
            out.push(3);
        }
        return;
    }
    let mut dst = vec![0xa5; len];
    let (code, pos, made, steps) = records::reconstruct(source, record, &mut dst);
    if mode == 1 {
        out.push(code);
        for field in [pos, made, steps] {
            out.extend_from_slice(&field.to_le_bytes());
        }
        out.extend_from_slice(&dst[..made]);
    }
    if code == 0 {
        assert!(actual == Some(dst));
    } else {
        assert!(actual.is_none());
    }
}
