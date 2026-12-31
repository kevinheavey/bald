//! Exercise all thunk offsets through the public header API.
use bald_x86_retpoline::{write_i386_header, write_iplt_thunk, write_x86_64_header};

fn main() {
    for i in 0..128u64 {
        for flag in [false, true] {
            let mut buf = [0x55u8; 64];
            let got = 0x8000 + i * 13;
            write_x86_64_header(&mut buf, 0x1000 + i * 16, got, flag);
            println!("{:?}", &buf[..]);
            write_i386_header(&mut buf, got, flag);
            println!("{:?}", &buf[..]);
            write_iplt_thunk(&mut buf, flag);
            println!("{:?}", &buf[..]);
        }
    }
}
