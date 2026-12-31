//! The same ownership boundary with the unmodified Rust implementation.
use bald_elf_relr::{WordSize, encode};
use std::mem::MaybeUninit;

#[repr(C)]
pub struct Encoded {
    storage: [MaybeUninit<usize>; 3],
}

#[repr(C)]
pub struct View {
    data: *const u64,
    len: usize,
}

const _: () = {
    assert!(size_of::<Encoded>() == size_of::<Vec<u64>>());
    assert!(align_of::<Encoded>() == align_of::<Vec<u64>>());
};

/// # Safety
/// The caller grants exclusive access to len initialized u64s for the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bald_relr_encode(data: *mut u64, len: usize, width: u64) -> Encoded {
    let size = match width {
        4 => WordSize::Four,
        8 => WordSize::Eight,
        _ => panic!("invalid ELF word size"),
    };
    let sites = unsafe { std::slice::from_raw_parts_mut(data, len) };
    let mut out = Encoded { storage: [MaybeUninit::uninit(); 3] };
    // SAFETY: the whole, aligned storage is reserved for the owned Vec.
    unsafe { std::ptr::from_mut(&mut out).cast::<Vec<u64>>().write(encode(sites, size)) }
    out
}

/// # Safety
/// An unchanged encoded buffer, borrowed until the view expires.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bald_relr_view(words: &Encoded) -> View {
    let items = unsafe { &*std::ptr::from_ref(words).cast::<Vec<u64>>() };
    View { data: items.as_ptr(), len: items.len() }
}

/// # Safety
/// This is the sole transfer back of an unchanged encoded buffer.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bald_relr_release(mut words: Encoded) {
    unsafe { std::ptr::from_mut(&mut words).cast::<Vec<u64>>().drop_in_place() }
}
