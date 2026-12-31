// The descriptor is created in a short-lived child. Linux closes it on exit.
// No signal is sent and the thread's signal mask stays unchanged.
use std::os::linux::signalfd4;

fn main() {
    let mask = [0, 2, 0, 0, 0, 0, 0, 0];
    let fd = signalfd4(0xffff_ffff, &mask, 8, 0x8_0000);
    assert!(fd >= 0);
    println!("open");
}
