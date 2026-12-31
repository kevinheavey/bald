//! Exercise the public interface without logging or comparing entropy.
use core::mem::MaybeUninit;

fn main() {
    for n in [0usize, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 255, 256, 257, 4095, 4096, 4097, 65_537] {
        let mut ready = vec![0xa5u8; n + 2];
        getrandom::fill(&mut ready[1..1 + n]).unwrap();
        assert_eq!(ready[0], 0xa5);
        assert_eq!(ready[n + 1], 0xa5);
        let mut storage = vec![MaybeUninit::<u8>::uninit(); n + 2];
        storage[0] = MaybeUninit::new(0x5a);
        storage[n + 1] = MaybeUninit::new(0xa5);
        let part = &mut storage[1..1 + n];
        let addr = part.as_mut_ptr().cast::<u8>();
        let filled = getrandom::fill_uninit(part).unwrap();
        assert_eq!(filled.len(), n);
        assert!(filled.as_mut_ptr() == addr);
        // SAFETY: both sentinel bytes were initialized outside the borrow.
        unsafe {
            assert_eq!(storage[0].assume_init(), 0x5a);
            assert_eq!(storage[n + 1].assume_init(), 0xa5);
        }
    }
    let _ = getrandom::u32().unwrap();
    let _ = getrandom::u64().unwrap();
    println!("18 initialized and 18 uninitialized slices, u32 and u64");
}
