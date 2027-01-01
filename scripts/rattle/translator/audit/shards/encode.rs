// Generate inputs with Bald's original encoders and a real Rayon pool.
use bald_debug_compress::{ZLIB_LEVEL, zlib, zstd};
use bald_par::Par;
use std::fs;

fn main() {
    let data = fs::read("plain.bin").unwrap();
    let threads: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
    Par::install(&pool, |par| {
        assert_eq!(rayon::current_num_threads(), threads);
        if std::env::args().nth(2).as_deref() == Some("levels") {
            for level in 2..=9 {
                fs::write(format!("level-{level}.bin"), zlib(par, &data, level)).unwrap();
            }
            return;
        }
        fs::write("zlib.bin", zlib(par, &data, ZLIB_LEVEL)).unwrap();
        fs::write("stored.bin", zlib(par, &data, 0)).unwrap();
        fs::write("zstd.bin", zstd(par, &data)).unwrap();
    });
}
