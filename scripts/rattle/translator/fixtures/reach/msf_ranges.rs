// Cross the 4 MiB parallel cut-over, 128-page job boundaries, and
// reserved bitmap gaps. Read the physical directory back independently.
use bald_par::Par;
use bald_pdb_msf_write::write::{SIGNATURE, build_msf_with_block_size};

fn word(bytes: &[u8], at: usize) -> usize {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize
}

fn check(image: &[u8], streams: &[Vec<u8>], width: usize) {
    assert!(image.len() > 4 * 1024 * 1024);
    assert_eq!(&image[..32], SIGNATURE);
    assert_eq!(word(image, 32), width);
    assert_eq!(word(image, 40) * width, image.len());
    let size = word(image, 44);
    let map = word(image, 52) * width;
    let mut seen = vec![false; image.len() / width];
    let mut claim = |block: usize| {
        assert!(block >= 4);
        assert_ne!(block % width, 1);
        assert_ne!(block % width, 2);
        assert!(!seen[block]);
        seen[block] = true;
        block * width
    };
    let mut directory = Vec::new();
    for i in 0..size.div_ceil(width) {
        let start = claim(word(image, map + 4 * i));
        directory.extend_from_slice(&image[start..start + width]);
    }
    assert_eq!(word(&directory, 0), streams.len());
    let mut at = 4 * (streams.len() + 1);
    for (i, data) in streams.iter().enumerate() {
        assert_eq!(word(&directory, 4 * i + 4), data.len());
        for piece in data.chunks(width) {
            let start = claim(word(&directory, at));
            assert_eq!(&image[start..start + piece.len()], piece);
            assert!(image[start + piece.len()..start + width].iter().all(|&b| b == 0));
            at += 4;
        }
    }
    assert_eq!(at, size);
}

fn main() {
    for width in [512, 4096] {
        let mut streams = Vec::new();
        for len in [0, 3, 128 * width, 128 * width + 1, width - 1, 5 * 1024 * 1024 + 1] {
            let data: Vec<u8> = (0..len).map(|i| ((i / 8191 + 31 * i + len) % 251) as u8).collect();
            streams.push(data);
        }
        let mut baseline = Vec::new();
        for workers in [1, 2, 4] {
            let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
            let image = Par::install(&pool, |par| build_msf_with_block_size(par, &streams, width).unwrap());
            check(&image, &streams, width);
            if workers == 1 {
                baseline = image;
            } else {
                assert_eq!(image, baseline);
            }
        }
    }
    println!("MSF stream pages checked");
}
