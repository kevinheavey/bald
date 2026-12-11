pub(super) const MAGIC: &[u8] = b"\0asm\x01\0\0\0";

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Expected {
    Valid,
    Invalid,
    InvalidFinal,
    Observe,
}

pub(super) struct Case {
    pub(super) name: String,
    pub(super) data: Vec<u8>,
    pub(super) expected: Expected,
}

impl Case {
    fn new(name: impl Into<String>, data: Vec<u8>, expected: Expected) -> Self {
        Self { name: name.into(), data, expected }
    }
}

fn leb(mut value: u64) -> Vec<u8> {
    let mut result = Vec::new();
    while value >= 128 {
        result.push((value as u8 & 0x7f) | 0x80);
        value >>= 7;
    }
    result.push(value as u8);
    result
}

fn sized(value: &[u8]) -> Vec<u8> {
    [leb(value.len() as u64).as_slice(), value].concat()
}

fn section(kind: u8, data: &[u8]) -> Vec<u8> {
    [&[kind][..], &sized(data)].concat()
}

fn custom(name: &str, payload: &[u8]) -> Vec<u8> {
    section(0, &[sized(name.as_bytes()).as_slice(), payload].concat())
}

fn linking(symbols: &[u8], extra: &[u8]) -> Vec<u8> {
    custom("linking", &[&[2][..], &section(8, symbols), extra].concat())
}

fn header(name: &str, len: u64) -> Vec<u8> {
    format!("{name:<16}{:<12}{:<6}{:<6}{:<8}{len:<10}`\n", "0", "0", "0", "644").into_bytes()
}

fn archive(object: &[u8]) -> Vec<u8> {
    let mut data = [&b"!<arch>\n"[..], &header("fixture.o/", object.len() as u64), object].concat();
    if !object.len().is_multiple_of(2) {
        data.push(b'\n');
    }
    data
}

struct Object {
    prefix: Vec<u8>,
    metadata: Vec<u8>,
    function: Vec<u8>,
    symbols: Vec<u8>,
    relocation: Vec<u8>,
    kind: u8,
}

impl Object {
    fn new(wide: bool) -> Self {
        let prefix = [
            MAGIC,
            &section(1, b"\x01\x60\x00\x01\x7f"),
            &section(3, b"\x01\x00"),
            &section(5, &[1, if wide { 4 } else { 0 }, 1]),
            &section(10, &[&[1][..], &sized(b"\x00\x41\x2a\x0b")].concat()),
            &section(11, &[1, 0, if wide { 0x42 } else { 0x41 }, 0, 0x0b, 8, 0, 0, 0, 0, 0, 0, 0, 0]),
        ]
        .concat();
        let function = [&[0, 0, 0][..], &sized(b"result")].concat();
        let datum = [&[1, 0][..], &sized(b"value"), &[0, 0, 8]].concat();
        let symbols = [&[2][..], &function, &datum].concat();
        let metadata = linking(&symbols, &[]);
        let kind = if wide { 16 } else { 5 };
        let relocation = vec![kind, 6, 1, 0];
        Self { prefix, metadata, function, symbols, relocation, kind }
    }

    fn with_metadata(&self, metadata: &[u8]) -> Vec<u8> {
        [self.prefix.as_slice(), metadata].concat()
    }

    fn with_linking(&self, symbols: &[u8], extra: &[u8]) -> Vec<u8> {
        self.with_metadata(&linking(symbols, extra))
    }

    fn with_relocation(&self, payload: &[u8]) -> Vec<u8> {
        [self.prefix.as_slice(), &self.metadata, &custom("reloc.DATA", payload)].concat()
    }

    fn object(&self) -> Vec<u8> {
        self.with_relocation(&[&[4, 1][..], &self.relocation].concat())
    }

    fn invalid_sections(&self) -> Vec<Case> {
        let maximum = leb(u32::MAX.into());
        let datum = sized(b"value");
        [
            ("truncated-section-header", [MAGIC, &[1]].concat()),
            ("oversized-section", [MAGIC, &[1], &maximum, &[0]].concat()),
            ("overflow-section-length", [MAGIC, &[1, 255, 255, 255, 255, 31]].concat()),
            ("unterminated-section-length", [MAGIC, &[1, 128, 128, 128, 128, 128, 128]].concat()),
            ("unknown-section", [self.prefix.as_slice(), &section(14, &[]), &self.metadata].concat()),
            ("duplicate-type", [self.prefix.as_slice(), &section(1, b"\x01\x60\x00\x01\x7f"), &self.metadata].concat()),
            ("missing-linking", self.prefix.clone()),
            ("duplicate-linking", [self.prefix.as_slice(), &self.metadata, &self.metadata].concat()),
            ("linking-version", self.with_metadata(&custom("linking", &[1]))),
            ("truncated-linking", self.with_metadata(&custom("linking", &[2, 8, 255]))),
            ("huge-symbol-count", self.with_linking(&maximum, &[])),
            (
                "invalid-defined-function",
                self.with_linking(&[&[1, 0, 0][..], &maximum, &sized(b"result")].concat(), &[]),
            ),
            ("invalid-imported-function", self.with_linking(&[&[1, 0, 16][..], &maximum].concat(), &[])),
            ("invalid-data-segment", self.with_linking(&[&[1, 1, 0][..], &datum, &maximum, &[0, 8]].concat(), &[])),
            (
                "data-symbol-out-of-bounds",
                self.with_linking(&[&[1, 1, 0][..], &datum, &[0], &maximum, &[8]].concat(), &[]),
            ),
            ("invalid-symbol-kind", self.with_linking(&[1, 255, 0], &[])),
            ("invalid-symbol-utf8", self.with_linking(&[1, 0, 0, 0, 1, 255], &[])),
            ("invalid-constructor", self.with_linking(&self.symbols, &section(6, &[&[1, 0][..], &maximum].concat()))),
            (
                "invalid-alignment",
                self.with_linking(&self.symbols, &section(5, &[&[1][..], &datum, &[64, 0]].concat())),
            ),
            (
                "invalid-relocation-section",
                self.with_relocation(&[maximum.as_slice(), &[1], &self.relocation].concat()),
            ),
            ("invalid-relocation-symbol", self.with_relocation(&[&[4, 1, self.kind, 6][..], &maximum, &[0]].concat())),
            ("invalid-relocation-offset", self.with_relocation(&[&[4, 1, self.kind][..], &maximum, &[1, 0]].concat())),
            ("invalid-relocation-kind", self.with_relocation(&[4, 1, 28, 6, 1, 0])),
            ("invalid-relocation-type", self.with_relocation(&[&[4, 1, 6, 6][..], &maximum].concat())),
            ("unpadded-relocation", self.with_relocation(&[4, 1, 3, 6, 1, 0])),
            (
                "overlapping-relocations",
                self.with_relocation(&[&[4, 2][..], &self.relocation, &self.relocation].concat()),
            ),
            ("truncated-relocation-addend", self.with_relocation(&[4, 1, self.kind, 6, 1, 128])),
        ]
        .into_iter()
        .map(|(name, data)| Case::new(name, data, Expected::Invalid))
        .collect()
    }

    fn relocation_overflow(&self) -> Case {
        let symbols =
            [&[2][..], &self.function, &[1], &leb(0x200), &sized(b"value"), &[0], &leb(1 << 32), &[0]].concat();
        let data =
            [self.prefix.as_slice(), &linking(&symbols, &[]), &custom("reloc.DATA", &[4, 1, 5, 6, 1, 0])].concat();
        Case::new("relocation-value-overflow", data, Expected::InvalidFinal)
    }
}

fn archive_cases(data: &[u8]) -> Vec<Case> {
    let archive_magic = &b"!<arch>\n"[..];
    let thin_magic = &b"!<thin>\n"[..];
    let empty_member = header("a.o/", 0);
    let mut cases = [
        ("archive-bad-trailer", [archive_magic, &empty_member[..58], b"xx"].concat()),
        ("archive-bad-size", [archive_magic, &empty_member[..48], b"not-a-size`\n"].concat()),
        ("archive-body-overflow", [archive_magic, &header("a.o/", 9_999_999_999)].concat()),
        ("archive-bad-name-offset", [archive_magic, &header("/9999", 0)].concat()),
        ("thin-missing-member", [thin_magic, &header("missing.o/", 20)].concat()),
        ("archive-malformed-member", archive(&[MAGIC, &[1]].concat())),
    ]
    .into_iter()
    .map(|(name, bytes)| Case::new(name, bytes, Expected::Invalid))
    .collect::<Vec<_>>();
    for length in 1..60 {
        for (magic, label) in [(archive_magic, "archive"), (thin_magic, "thin")] {
            cases.push(Case::new(
                format!("{label}-header-{length}"),
                [magic, &empty_member[..length]].concat(),
                Expected::Invalid,
            ));
        }
    }
    cases.push(Case::new(
        "archive-trailing-header",
        [archive(data).as_slice(), &header("next.o/", 0)[..17]].concat(),
        Expected::Invalid,
    ));
    cases
}

pub(super) fn cases(wide: bool) -> Vec<Case> {
    let object = Object::new(wide);
    let data = object.object();
    let mut odd = data.clone();
    if odd.len().is_multiple_of(2) {
        odd.extend(custom("x", &[]));
    }
    if odd.len().is_multiple_of(2) {
        odd.extend(custom("xy", &[]));
    }
    assert!(!odd.len().is_multiple_of(2));
    let mut unpadded = archive(&odd);
    unpadded.pop().unwrap();
    let mut cases = [
        ("valid-object", data.clone()),
        ("valid-archive", archive(&data)),
        ("valid-empty-archive", b"!<arch>\n".to_vec()),
        ("valid-empty-thin", b"!<thin>\n".to_vec()),
        ("valid-omitted-final-padding", unpadded),
    ]
    .into_iter()
    .map(|(name, bytes)| Case::new(name, bytes, Expected::Valid))
    .collect::<Vec<_>>();
    cases.extend(object.invalid_sections());
    let mut archives = archive_cases(&data);
    let partial_headers = archives.split_off(6);
    cases.extend(archives);
    if wide {
        cases.push(object.relocation_overflow());
    }
    cases.extend(partial_headers);
    // Keep the previous seeded corpus reproducible across the driver migration.
    let mut rng = FixtureRandom::new(0xBA1D + u32::from(wide));
    for index in 0..256 {
        let mut mutated = data.clone();
        for _ in 0..(1 + rng.below(4)) {
            let offset = rng.below(mutated.len());
            mutated[offset] ^= (1 + rng.below(255)) as u8;
        }
        cases.push(Case::new(format!("mutation-{index}"), mutated, Expected::Observe));
    }
    for cut in 0..data.len() {
        cases.push(Case::new(format!("truncation-{cut}"), data[..cut].to_vec(), Expected::Observe));
    }
    cases
}

/// MT19937 with the integer seed and bounded draws used by the Python corpus.
struct FixtureRandom {
    state: [u32; 624],
    index: usize,
}

impl FixtureRandom {
    fn new(seed: u32) -> Self {
        let mut state = [0u32; 624];
        state[0] = 19_650_218;
        for i in 1..state.len() {
            let previous = state[i - 1];
            state[i] = 1_812_433_253u32.wrapping_mul(previous ^ (previous >> 30)).wrapping_add(i as u32);
        }
        let mut i = 1;
        for _ in 0..state.len() {
            let previous = state[i - 1];
            state[i] = (state[i] ^ (previous ^ (previous >> 30)).wrapping_mul(1_664_525)).wrapping_add(seed);
            i += 1;
            if i == state.len() {
                state[0] = state[i - 1];
                i = 1;
            }
        }
        for _ in 1..state.len() {
            let previous = state[i - 1];
            state[i] = (state[i] ^ (previous ^ (previous >> 30)).wrapping_mul(1_566_083_941)).wrapping_sub(i as u32);
            i += 1;
            if i == state.len() {
                state[0] = state[i - 1];
                i = 1;
            }
        }
        state[0] = 0x8000_0000;
        Self { state, index: 624 }
    }

    fn next(&mut self) -> u32 {
        if self.index == self.state.len() {
            for i in 0..self.state.len() {
                let x = (self.state[i] & 0x8000_0000) | (self.state[(i + 1) % 624] & 0x7fff_ffff);
                let odd = if x & 1 != 0 { 0x9908_b0df } else { 0 };
                self.state[i] = self.state[(i + 397) % 624] ^ (x >> 1) ^ odd;
            }
            self.index = 0;
        }
        let mut x = self.state[self.index];
        self.index += 1;
        x ^= x >> 11;
        x ^= (x << 7) & 0x9d2c_5680;
        x ^= (x << 15) & 0xefc6_0000;
        x ^ (x >> 18)
    }

    fn below(&mut self, bound: usize) -> usize {
        let bits = u32::try_from(bound).unwrap().ilog2() + 1;
        loop {
            let selected = (self.next() >> (32 - bits)) as usize;
            if selected < bound {
                return selected;
            }
        }
    }
}
