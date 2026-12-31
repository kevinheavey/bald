// Linux AT_FDCWD is -100 as a 32-bit word. The last argument is
// RENAME_EXCHANGE. Every path slice includes its terminating byte.
use std::os::linux::{rename, renameat2};

fn main() {
    let swap = renameat2(0xffff_ff9c, b"new\0", 0xffff_ff9c, b"out\0", 2);
    println!("{}", swap);
    if swap == -38 {
        let aside = rename(b"out\0", b"old\0");
        println!("{}", aside);
        if aside == 0 {
            let install = rename(b"new\0", b"out\0");
            println!("{}", install);
            if install < 0 {
                println!("{}", rename(b"old\0", b"out\0"));
            }
        }
    }
}
