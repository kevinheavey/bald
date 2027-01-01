use bald_par::{self, Par};
use std::sync::Mutex;

type Id = [u8; 16];
type Entry = (Id, Vec<u8>);

fn keys(data: &[u8], level: u8) -> Vec<Id> {
    use bald_relink_reuse::Key;
    let mut keys = Vec::new();
    for (i, shard) in data.chunks(256 << 10).enumerate() {
        let mut key = Key::default();
        if level == 255 {
            key.bytes(b"zstd-shard");
        } else {
            key.bytes(b"zlib-shard");
            key.word(u64::from(level));
            key.word(u64::from(i + 1 == data.len().div_ceil(256 << 10)));
        }
        key.bytes(shard);
        let id = key.finish();
        keys.push(id);
        let mut reference = Key::with_capacity(64);
        reference.bytes(b"compression-input-references");
        reference.bytes(&id);
        keys.push(reference.finish());
    }
    keys
}

fn blob(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(bytes);
}

fn field(input: &mut &[u8]) -> usize {
    let (head, rest) = input.split_at(4);
    *input = rest;
    u32::from_le_bytes(head.try_into().unwrap()) as usize
}

fn take<'a>(input: &mut &'a [u8]) -> &'a [u8] {
    let n = field(input);
    let (head, rest) = input.split_at(n);
    *input = rest;
    head
}

fn main() {
    let raw = std::fs::read("requests.bin").unwrap();
    let mut src = raw.as_slice();
    let mut out = Vec::new();
    let mut index = 0usize;
    while !src.is_empty() {
        let level = src[0];
        let n = src[1] as usize;
        src = &src[2..];
        let source = take(&mut src);
        if level == 254 {
            blob(&mut out, &output::packed(source, take(&mut src)));
            continue;
        }
        assert!(source.len() >= 8192);
        let ids = keys(source, level);
        let mut entries = Vec::new();
        for _ in 0..field(&mut src) {
            let index = field(&mut src);
            let id = if index == u32::MAX as usize {
                let key = src[..16].try_into().unwrap();
                src = &src[16..];
                key
            } else {
                ids[index]
            };
            let payload = take(&mut src);
            assert!(!payload.is_empty());
            entries.push((id, payload.to_vec()));
        }
        let threads = Mutex::new(Vec::new());
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(n)
            .spawn_handler(|worker| {
                let t = std::thread::Builder::new().stack_size(8 << 20).spawn(move || worker.run())?;
                threads.lock().unwrap().push(t);
                Ok(())
            })
            .build()
            .unwrap();
        Par::install(&pool, |par| {
            assert_eq!(rayon::current_num_threads(), n);
            execute(&mut out, index, par, level, source, &ids, entries);
        });
        drop(pool);
        for worker in threads.into_inner().unwrap() {
            worker.join().unwrap();
        }
        index += 1;
    }
    std::fs::write("answers.bin", &out).unwrap();
}
