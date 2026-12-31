//! Thin lifetime adapter for Bazel's Rattle Rust shims. Bald and Bazel use
//! different rustc versions. Only this C ABI crosses the toolchain boundary.
use std::ffi::c_void;
use std::ptr::NonNull;

#[repr(C)]
struct View {
    data: *const u8,
    len: usize,
}

#[link(name = "host")]
unsafe extern "C" {
    fn inputs_new() -> *mut c_void;
    fn inputs_file(owner: *const c_void, index: usize) -> View;
    fn inputs_address(owner: *const c_void) -> usize;
    fn inputs_guard(owner: *mut c_void, len: usize, right: bool, mode: u8) -> View;
    fn inputs_finish(owner: *mut c_void) -> bool;
    fn inputs_check(
        data: *const u8,
        len: usize,
        searches: *const usize,
        count: usize,
        fields: *const usize,
        words: usize,
        capacity: usize,
    ) -> bool;
}

// A unique, thread-local owner for the whole run. No per-file handles.
pub struct Inputs(Option<NonNull<c_void>>);

impl Inputs {
    fn release(&mut self) -> bool {
        let Some(host) = self.0.take() else { return false };
        // SAFETY: the only constructor obtains a fresh owner. The mutable
        // borrow excludes all its views. take() ensures exactly one release.
        unsafe { inputs_finish(host.as_ptr()) }
    }
}
impl Drop for Inputs {
    fn drop(&mut self) {
        self.release();
    }
}

pub fn open() -> Inputs {
    // SAFETY: no arguments. Null is an initialization failure.
    Inputs(NonNull::new(unsafe { inputs_new() }))
}

pub fn finish(mut owner: Inputs) -> bool {
    owner.release()
}

pub fn file(owner: &Inputs, index: usize) -> &[u8] {
    let Some(host) = owner.0 else { return &[] };
    // SAFETY: LinkStorage retains each read-only view until inputs_finish.
    // The host creates the files privately and never modifies a live input.
    unsafe {
        let view = inputs_file(host.as_ptr(), index);
        std::slice::from_raw_parts(view.data, view.len)
    }
}

pub fn address(owner: &Inputs) -> usize {
    let Some(host) = owner.0 else { return 0 };
    // SAFETY: the handle is live and the host reads only its address record.
    unsafe { inputs_address(host.as_ptr()) }
}

pub fn guard(owner: &mut Inputs, len: usize, right: bool, mode: u8) -> &[u8] {
    let Some(host) = owner.0 else { return &[] };
    // SAFETY: the host returns a range between its guards. The exclusive
    // borrow prevents another fill or a release for the entire view.
    unsafe {
        let view = inputs_guard(host.as_ptr(), len, right, mode);
        std::slice::from_raw_parts(view.data, view.len)
    }
}

pub fn check(data: &[u8], searches: &[usize], fields: &[usize], capacity: usize) -> bool {
    // SAFETY: the host reads the three exact ranges within this call.
    unsafe {
        inputs_check(
            data.as_ptr(),
            data.len(),
            searches.as_ptr(),
            searches.len(),
            fields.as_ptr(),
            fields.len(),
            capacity,
        )
    }
}
