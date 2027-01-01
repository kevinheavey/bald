// Fixed-output retry and streaming observations, independent of the
// native trace. Direct output is fully initialized even on error.
struct Journal {
    direct: Vec<u8>,
    rows: Vec<(u8, usize, usize, usize)>,
    ends: Vec<(usize, usize)>,
    reads: Vec<(usize, usize, usize)>,
    bytes: Vec<u8>,
}

fn append_size(out: &mut Vec<u8>, n: usize) {
    out.extend_from_slice(&n.to_le_bytes());
}

fn blob(out: &mut Vec<u8>, value: &[u8]) {
    append_size(out, value.len());
    out.extend_from_slice(value);
}

impl Journal {
    fn new() -> Self {
        Self {
            direct: Vec::new(),
            rows: Vec::new(),
            ends: Vec::new(),
            reads: Vec::new(),
            bytes: Vec::new(),
        }
    }

    fn fixed(&mut self, n: Option<usize>, failure: &str, dst: &[u8]) {
        self.direct.push(u8::from(n.is_some()));
        append_size(&mut self.direct, n.unwrap_or(0));
        blob(&mut self.direct, failure.as_bytes());
        self.direct.extend_from_slice(dst);
    }

    fn record(&mut self, code: u8, pos: usize, budget: usize, out: &Vec<u8>) {
        self.rows.push((code, pos, out.len(), budget));
        self.ends.push((self.reads.len(), out.capacity()));
        let written = self.bytes.len();
        self.bytes.extend_from_slice(&out[written..]);
    }

    fn save(&self, response: &mut Vec<u8>) {
        blob(response, &self.direct);
        append_size(response, self.rows.len());
        for (code, end, made, budget) in self.rows.iter().copied() {
            response.push(code);
            append_size(response, end);
            append_size(response, made);
            append_size(response, budget);
        }
        for (count, capacity) in self.ends.iter().copied() {
            append_size(response, count);
            append_size(response, capacity);
        }
        append_size(response, self.reads.len());
        for (want, made, rest) in self.reads.iter().copied() {
            append_size(response, want);
            append_size(response, made);
            append_size(response, rest);
        }
        blob(response, &self.bytes);
    }
}

// Observe the actual StreamingDecoder::read calls. Both it and this
// wrapper inherit the default read_buf. Preserve the error object.
struct Watched<'a, 'b, 'c> {
    decoder: ruzstd::decoding::StreamingDecoder<&'b mut &'c [u8], ruzstd::decoding::FrameDecoder>,
    reads: &'a mut Vec<(usize, usize, usize)>,
}

impl std::io::Read for Watched<'_, '_, '_> {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        let result = self.decoder.read(buf);
        let got = match &result {
            Ok(n) => *n,
            Err(_) => usize::MAX,
        };
        self.reads.push((buf.len(), got, self.decoder.get_ref().len()));
        result
    }
}
