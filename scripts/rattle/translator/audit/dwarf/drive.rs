// Framed requests describe parsed ELF views, including the precise wire
// relocation and symbol indices. Only known fixture shapes are admitted.
struct Input<'a>(&'a [u8]);

impl<'a> Input<'a> {
    fn take(&mut self, n: usize) -> &'a [u8] {
        let (value, rest) = self.0.split_at(n);
        self.0 = rest;
        value
    }

    fn int(&mut self) -> usize {
        u32::from_le_bytes(self.take(4).try_into().unwrap()) as usize
    }

    fn long(&mut self) -> u64 {
        u64::from_le_bytes(self.take(8).try_into().unwrap())
    }

    fn bytes(&mut self) -> &'a [u8] {
        let n = self.int();
        self.take(n)
    }

    fn sections(&mut self) -> Vec<Section<'a>> {
        let mut sections = Vec::new();
        for _ in 0..self.int() {
            sections.push(Section {
                name: self.bytes(),
                data: self.bytes(),
                kind: self.int() as u32,
                flags: self.long(),
                addr: self.long(),
                offset: self.long(),
                size: self.long(),
                align: self.long(),
                entsize: self.long(),
                link: self.int(),
                info: self.int(),
            });
        }
        sections
    }

    fn elf(&mut self, kind: u16) -> Elf<'a> {
        let sections = self.sections();
        let mut symbols = Vec::new();
        for _ in 0..self.int() {
            symbols.push(bald_validate_elf::Symbol {
                name: self.bytes(),
                bind: 1,
                kind: 0,
                vis: 0,
                section: self.int(),
                value: self.long(),
                size: 0,
            });
        }
        let mut relas = Vec::new();
        for _ in 0..self.int() {
            relas.push(Rela {
                section: self.int(),
                offset: self.long(),
                kind: self.int() as u32,
                symbol: self.int(),
                addend: self.long() as i64,
            });
        }
        Elf { kind, entry: 0, phoff: 0, sections, segments: Vec::new(), symbols, relas }
    }
}

fn append(out: &mut Vec<u8>, data: &[u8]) {
    out.extend_from_slice(&(data.len() as u32).to_le_bytes());
    out.extend_from_slice(data);
}

fn reply(out: &mut Vec<u8>, result: Result<usize, ReadError>) {
    match result {
        Ok(n) => {
            out.push(0);
            out.extend_from_slice(&(n as u64).to_le_bytes());
        }
        Err(ReadError::Malformed(text)) => {
            out.push(1);
            append(out, text.as_bytes());
        }
        Err(ReadError::Unsupported(text)) => {
            out.push(2);
            append(out, text.as_bytes());
        }
    }
}

fn command(align: u8, modes: &[u8]) -> Option<Invocation> {
    let driver = match align {
        0 => return None,
        1 => Driver::Lld,
        8 => Driver::Gnu,
        _ => panic!("unexpected driver"),
    };
    let flags = modes
        .iter()
        .map(|m| {
            match *m {
                0 => "--compress-debug-sections=none",
                1 => "--compress-debug-sections=zlib",
                2 => "--compress-debug-sections=zstd",
                3 => "--strip-debug",
                4 => "--relax",
                _ => panic!("bad debug flag"),
            }
            .to_string()
        })
        .collect();
    Some(options(driver, flags))
}

fn handle(mut input: Input<'_>) -> Vec<u8> {
    let mut out = Vec::new();
    let [op, kind, align, stripped] = *input.take(4).first_chunk::<4>().unwrap();
    let codec = match kind {
        1 => codec::Codec::Zlib,
        2 => codec::Codec::Zstd,
        _ => panic!("unexpected codec"),
    };
    let budget = input.long();
    match op {
        0 => {
            let published = if kind == 1 { published::Codec::Zlib } else { published::Codec::Zstd };
            // The real checker clears previously supplied storage, mutates
            // metadata as each header succeeds, then installs the new views.
            let mut storage = vec![vec![1, 2, 3]];
            let mut sections = input.sections();
            let value = published::expand(&mut sections, &mut storage, budget, u64::from(align), published);
            reply(&mut out, value);
            for s in sections {
                out.extend_from_slice(&s.flags.to_le_bytes());
                out.extend_from_slice(&s.size.to_le_bytes());
                out.extend_from_slice(&s.align.to_le_bytes());
                append(&mut out, s.data);
            }
            out.extend_from_slice(&(storage.len() as u32).to_le_bytes());
            for buf in storage {
                append(&mut out, &buf);
            }
        }
        1 => reply(&mut out, codec.shrinks(input.bytes()).map(usize::from)),
        2 => {
            let cmd = command(align, input.bytes());
            let output = input.elf(2);
            let mut objects = Vec::new();
            for _ in 0..input.int() {
                objects.push(input.elf(1));
            }
            let mut inputs = Vec::new();
            for _ in 0..input.int() {
                inputs.push(input.bytes());
            }
            let result = prepare(&output, cmd.as_ref(), &objects, &inputs, stripped != 0);
            reply(&mut out, result.map(|fields| fields.merged.len()));
        }
        3 => {
            assert!(budget <= 32 << 20);
            let n = budget as usize;
            let mut scratch = vec![0x6d; n + 2];
            let dest = &mut scratch[1..n + 1];
            let success = codec::decode_into(codec, input.bytes(), dest);
            reply(&mut out, Ok(usize::from(success)));
            append(&mut out, dest);
            assert_eq!(scratch[0], 0x6d);
            assert_eq!(scratch[n + 1], 0x6d);
        }
        _ => panic!("unexpected operation"),
    }
    assert!(input.0.is_empty());
    out
}

fn main() {
    let data = std::fs::read("requests.bin").unwrap();
    let mut input = Input(&data);
    let mut answers = Vec::new();
    while !input.0.is_empty() {
        append(&mut answers, &handle(Input(input.bytes())));
    }
    std::fs::write("answers.bin", &answers).unwrap();
}
