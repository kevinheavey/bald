// Append this identical timed workload to both dispatch clients. The atomic
// observation, indirect call and result check are all inside the loop.
#[inline(never)]
pub fn measure() {
    let bytes = [0u8; 3];
    let mut i = 0usize;
    while i < 20_000_000 {
        assert_eq!(lookup(&bytes), 2);
        i += 1;
    }
}

fn main() {
    assert_eq!(lookup(&[0; 3]), 2);
    measure();
    assert_eq!(RESOLUTIONS.load(Ordering::Relaxed), 1);
}
