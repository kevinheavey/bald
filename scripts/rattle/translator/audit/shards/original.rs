// Compare with the public, unmodified library wherever possible. The
// direct calls below also check the private source extraction and flags.
use anyhow::{Context, Result};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_elf_abi::Shdr;
use bald_elf_types::{ELFCOMPRESS_ZLIB, ELFCOMPRESS_ZSTD, SHF_COMPRESSED, SHT_NOBITS};
use bald_error::implementation::{literal, message as msg};
use bald_input_storage::LinkStorage;
use bald_par::{self, Par};
use std::sync::Mutex;

fn diagnostic(e: anyhow::Error) -> Reply {
    assert_eq!(e.chain().count(), 1);
    let message = e.to_string();
    let error: &dyn std::error::Error = e.as_ref();
    let raw = format!("{error:?}");
    let code = if e.downcast_ref::<&'static str>().is_some() {
        1
    } else {
        assert!(e.downcast_ref::<String>().is_some());
        2
    };
    let code = if raw == message {
        code + 2 // Option::context and with_context use DisplayError.
    } else {
        assert_eq!(raw, format!("{message:?}"));
        code
    };
    Reply { code, first: 0, second: 0, message, bytes: Vec::new() }
}

fn public(c: &Case, par: &Par) -> Reply {
    match c.op {
        0 => answer(bald_input_decompress::inflate_in(par, c.codec, c.size, c.wire)),
        2 => answer(bald_input_decompress::inflate(c.codec, c.size, c.wire)),
        8 => {
            let storage = LinkStorage::new();
            match bald_input_decompress::decompress_section(
                &storage,
                c.wire,
                &c.header(),
                c.flags & 4 != 0,
                c.flags & 2 != 0,
                c.flags & 1 != 0,
            ) {
                Ok((bytes, align)) => ok(bytes.to_vec(), align, 0),
                Err(e) => diagnostic(e),
            }
        }
        10 => answer(
            bald_input_decompress::section_data(c.wire, &[c.header()], c.size as usize, "archive.o")
                .map(|data| data.to_vec()),
        ),
        16 => {
            let encoded = match c.codec {
                ELFCOMPRESS_ZLIB => bald_debug_compress::zlib(par, c.wire, c.align as u8),
                ELFCOMPRESS_ZSTD => bald_debug_compress::zstd(par, c.wire),
                _ => panic!("unknown encoding"),
            };
            ok(encoded, 0, 0)
        }
        _ => return drive(c, par),
    }
}

fn execute(c: &Case, n: usize, iterations: u8) -> Reply {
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
    let r = Par::install(&pool, |par| {
        assert_eq!(rayon::current_num_threads(), n);
        if iterations == 0 {
            let result = drive(c, par);
            if matches!(c.op, 0 | 2 | 8 | 10 | 16) {
                assert_eq!(public(c, par), result);
            }
            return result;
        }
        // Use public Cargo entry points for the eager and serial lld
        // timings. The private BFD loop is extracted from that source.
        assert!(matches!(c.op, 0 | 2 | 3 | 16));
        for _ in 1..iterations {
            let r = public(c, par);
            assert!(r.code == 0 && r.bytes.len() as u64 == c.expected_length());
        }
        public(c, par)
    });
    drop(pool);
    for worker in threads.into_inner().unwrap() {
        worker.join().unwrap();
    }
    r
}

use bald_input_decompress::sections;

fn policy(defer: bool, overlap: bool) -> LinkStorage {
    let storage = LinkStorage::new();
    storage.set_section_policy(false, defer);
    storage.set_overlap_debug(overlap);
    storage
}

fn paired<T: Send>(par: &Par, job: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let (a, b) = par.join(|_| job(0), |_| job(1));
    vec![a, b]
}

fn with_object<T>(par: &Par, _: &[u8], f: impl FnOnce(&Par) -> T) -> T {
    f(par)
}

fn section_causes(error: anyhow::Error) -> Vec<String> {
    error.chain().map(|e| e.to_string()).collect()
}
