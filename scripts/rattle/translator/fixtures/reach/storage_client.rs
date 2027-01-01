//! Exercise the selected process allocator through standard heap clients.
#[global_allocator]
static GLOBAL: bald_bumpalloc::Bump = bald_bumpalloc::Bump;

fn verify(seed: u8) -> Vec<u8> {
    let mut bytes = vec![seed; 63];
    // Merely checking the values would also pass on the default heap.
    let (low, high) = bald_bumpalloc::carved_range().unwrap();
    let base = bytes.as_ptr() as usize;
    assert!(low <= base && base + bytes.len() <= high);
    bytes.resize(9001, 42);
    assert_eq!(bytes[62], seed);
    assert_eq!(bytes[63], 42);
    assert_eq!(bytes[9000], 42);
    bytes.truncate(77);
    bytes.shrink_to_fit();
    assert_eq!(bytes[62], seed);
    assert_eq!(bytes[76], 42);
    let zeros = std::hint::black_box(vec![0u64; 79]);
    for word in &zeros {
        assert_eq!(*word, 0);
    }
    bytes
}

fn main() {
    for seed in 1..=19 {
        let local = verify(seed);
        // Transfer both directions. Each thread returns a block allocated
        // in the other thread to the shared process allocator.
        let remote = std::thread::spawn(move || {
            assert_eq!(local[62], seed);
            drop(local);
            verify(seed + 1)
        })
        .join()
        .unwrap();
        assert_eq!(remote[62], seed + 1);
        assert_eq!(remote[76], 42);
    }
    println!("allocator ok");
}
