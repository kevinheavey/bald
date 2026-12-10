//! Rust translation of t_tls_ansi, t_tls_c11 and t_tls_cpp.
#![no_std]

mod runtime;

use core::arch::asm;
use core::ptr::null_mut;
use runtime::{Handle, check, thread};

#[used]
#[unsafe(link_section = ".tls$T")]
static mut TLS_VALUE: u32 = 0;

unsafe extern "C" {
    static _tls_index: u32;
}

fn tls_address() -> *mut u32 {
    let address: *mut u32;
    unsafe {
        // Win64's TLS vector comes from the TEB. SECREL selects the offset
        // within this image's loader-allocated TLS block.
        asm!(
            "mov {address}, gs:[0x58]",
            "mov {index:e}, dword ptr [rip + {tls_index}]",
            "mov {address}, [{address} + {index} * 8]",
            "lea {address}, [{address} + {template}@SECREL32]",
            address = out(reg) address,
            index = out(reg) _,
            tls_index = sym _tls_index,
            template = sym TLS_VALUE,
            options(nostack, preserves_flags, readonly),
        );
    }
    address
}

extern "system" fn worker(_: Handle) -> u32 {
    let value = tls_address();
    unsafe {
        check(*value == 0);
        *value += 1;
        check(*value == 1);
    }
    0
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    let value = tls_address();
    check(unsafe { *value } == 0);
    if cfg!(cpp) {
        for _ in 0..4 {
            thread(worker, null_mut());
        }
        check(unsafe { *value } == 0);
    } else {
        let delta = core::hint::black_box(0x1234);
        unsafe {
            *value += delta;
            check(*value == delta);
        }
        thread(worker, null_mut());
        check(unsafe { *value } == delta);
    }
    0
}
