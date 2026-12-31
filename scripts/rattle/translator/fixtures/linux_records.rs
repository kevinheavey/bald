//! The same driver is compiled with Rust and translated for Rattle.
use linux_raw_sys::elf::{Elf_Dyn, Elf_Dyn_Union};
use linux_raw_sys::general::{
    __sifields__bindgen_ty_4 as Child, compat_statfs64, epoll_event, sigaction,
    siginfo__bindgen_ty_1__bindgen_ty_1 as Fields, siginfo_t, sigval, uffd_msg, uffd_msg__bindgen_ty_1 as MessageData,
    uffd_msg__bindgen_ty_1__bindgen_ty_2 as Fork, uffd_msg__bindgen_ty_1__bindgen_ty_3 as Remap,
};

#[inline(never)]
pub fn event_data(event: &epoll_event) -> u64 {
    event.data
}

#[inline(never)]
pub fn store_event(event: &mut epoll_event, data: u64) {
    event.data = data;
}

#[inline(never)]
pub fn block_count(stats: &compat_statfs64) -> u64 {
    stats.f_blocks
}

/// The dynamic entry's eight value bytes must all be initialized.
#[inline(never)]
pub unsafe fn dynamic_value(entry: &Elf_Dyn) -> usize {
    unsafe { entry.d_un.d_ptr }
}

/// The data member must hold a valid remap event.
#[inline(never)]
pub unsafe fn remap_length(message: &uffd_msg) -> u64 {
    let remap = unsafe { message.arg.remap };
    remap.len
}

/// Only the four bytes of the child status must be initialized.
#[inline(never)]
pub unsafe fn child_status(info: &siginfo_t) -> i32 {
    unsafe { info.__bindgen_anon_1.__bindgen_anon_1._sifields._sigchld._status }
}

fn partial_signals() {
    // Both union members start at zero. Check the remaining offsets
    // before initializing exactly one integer at the kernel ABI offset.
    assert_eq!(core::mem::offset_of!(siginfo_t, __bindgen_anon_1), 0);
    assert_eq!(core::mem::offset_of!(Fields, _sifields), 16);
    assert_eq!(core::mem::offset_of!(Child, _status), 8);
    for status in [i32::MIN, -1, 0, 11, i32::MAX] {
        let mut info = core::mem::MaybeUninit::<siginfo_t>::uninit();
        // The only field of siginfo_t is a union. All other bytes
        // remain uninitialized and must never be read as a full member.
        unsafe {
            info.as_mut_ptr().cast::<u8>().add(24).cast::<i32>().write(status);
            let value = child_status(&*info.as_ptr());
            assert_eq!(value, status);
        }
    }
}

fn records() -> u64 {
    assert_eq!(core::mem::align_of::<epoll_event>(), 1);
    assert_eq!(core::mem::size_of::<epoll_event>(), 12);
    assert_eq!(core::mem::align_of::<uffd_msg>(), 1);
    assert_eq!(core::mem::size_of::<uffd_msg>(), 32);
    assert_eq!(core::mem::align_of::<compat_statfs64>(), 4);
    assert_eq!(core::mem::size_of::<compat_statfs64>(), 84);
    let mut sum = 0u64;
    for i in 0..65536u32 {
        let start = 1 + (i as usize & 7);
        let mut bytes = [0x55u8; 41];
        let mut expected = bytes;
        let flags = i.wrapping_mul(0x1234_567b);
        let n = (flags as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        // The two integer fields can represent every bit pattern.
        let event = unsafe { &mut *bytes.as_mut_ptr().add(start).cast::<epoll_event>() };
        event.events = flags;
        store_event(event, n);
        let read = event_data(event);
        assert_eq!(read, n);
        expected[start..start + 4].copy_from_slice(&flags.to_ne_bytes());
        expected[start + 4..start + 12].copy_from_slice(&n.to_ne_bytes());
        assert_eq!(bytes, expected);
        let d = Elf_Dyn { d_tag: 2, d_un: Elf_Dyn_Union { d_val: n } };
        // All eight value bytes are initialized by d_val.
        let value = unsafe { dynamic_value(&d) };
        assert_eq!(value, n as usize);
        let mut words = [0x5555_5555u32; 23];
        let index = (i & 1) as usize;
        // This record contains only integer fields or arrays of them.
        let stats = unsafe { &mut *words.as_mut_ptr().add(index).cast::<compat_statfs64>() };
        stats.f_blocks = n;
        assert_eq!(block_count(stats), n);
        assert_eq!(words[index + 2], n as u32);
        assert_eq!(words[index + 3], (n >> 32) as u32);
        assert_eq!(words[index + 1], 0x5555_5555);
        assert_eq!(words[index + 4], 0x5555_5555);
        let data = MessageData { remap: Remap { from: 4, to: 11, len: n } };
        // Initialize all 32 bytes before examining the physical buffer.
        let ptr = unsafe { bytes.as_mut_ptr().add(start).cast::<uffd_msg>() };
        unsafe { ptr.write(uffd_msg { event: 7, reserved1: 0, reserved2: 0, reserved3: 0, arg: data }) };
        let len = unsafe { remap_length(&*ptr) };
        assert_eq!(len, n);
        expected[start..start + 32].fill(0);
        expected[start] = 7;
        expected[start + 8] = 4;
        expected[start + 16] = 11;
        expected[start + 24..start + 32].copy_from_slice(&n.to_ne_bytes());
        assert_eq!(bytes, expected);
        // A smaller member leaves the rest of the union unspecified.
        // Do not inspect the tail of this value as initialized bytes.
        let mut short = uffd_msg { event: 8, reserved1: 0, reserved2: 0, reserved3: 0, arg: data };
        short.arg = MessageData { fork: Fork { ufd: flags } };
        let fork = unsafe { short.arg.fork };
        assert_eq!(fork.ufd, flags);
        sum = sum.wrapping_add(read).wrapping_add(value as u64).wrapping_add(len).wrapping_add(fork.ufd as u64);
    }
    sum
}

unsafe extern "C" fn handler(_: i32) {}
unsafe extern "C" fn restore() {}

fn signals() {
    let mut byte = 37u8;
    let ptr = &raw mut byte;
    let data = sigval { sival_ptr: ptr.cast() };
    let raw = unsafe { data.sival_ptr };
    assert_eq!(raw.cast::<u8>(), ptr);
    unsafe { *raw.cast::<u8>() = 89 };
    assert_eq!(byte, 89);
    let empty = sigaction { sa_handler: None, sa_flags: 23, sa_restorer: None, sa_mask: 47 };
    let full = sigaction { sa_handler: Some(handler), sa_restorer: Some(restore), ..empty };
    assert_eq!(format!("{empty:?}"), "sigaction { sa_handler: None, sa_flags: 23, sa_restorer: None, sa_mask: 47 }");
    // Separate conversions of the same function item may produce different
    // addresses. Compare with the exact pointers stored in the record.
    let address = unsafe { core::mem::transmute::<unsafe extern "C" fn(i32), *const ()>(full.sa_handler.unwrap()) };
    let resume = unsafe { core::mem::transmute::<unsafe extern "C" fn(), *const ()>(full.sa_restorer.unwrap()) };
    assert_eq!(
        format!("{full:?}"),
        format!(
            "sigaction {{ sa_handler: Some({address:p}), sa_flags: 23, sa_restorer: Some({resume:p}), sa_mask: 47 }}"
        )
    );
}

fn main() {
    signals();
    partial_signals();
    println!("65536 records {}", records());
}
