use std::ffi::c_void;
use std::ptr::NonNull;

#[repr(C)]
struct Request {
    kind: u8,
    len: usize,
    seed: u32,
}

#[link(name = "host")]
unsafe extern "C" {
    fn object_open(request: Request) -> *mut c_void;
    fn object_status(p: *const c_void) -> i32;
    fn object_start(p: *const c_void, which: u8) -> *const u8;
    fn object_len(p: *const c_void, which: u8) -> usize;
    fn object_advise(p: *mut c_void) -> i32;
    fn object_drop(p: *mut c_void);
}

pub struct Object(NonNull<c_void>);
pub fn load(kind: u8, len: usize, seed: u32) -> Object {
    // The handle owns a successful object or its error, including failures.
    Object(NonNull::new(unsafe { object_open(Request { kind, len, seed }) }).unwrap())
}
pub fn status(o: &Object) -> i32 {
    unsafe { object_status(o.0.as_ptr()) }
}
pub fn view(o: &Object, which: u8) -> &[u8] {
    let p = o.0.as_ptr();
    // SAFETY: shared immutable ranges, stable under this owner until drop.
    // The error and invalid-selector cases return the same empty slice.
    unsafe { std::slice::from_raw_parts(object_start(p, which), object_len(p, which)) }
}
pub fn discard(o: &mut Object) -> i32 {
    unsafe { object_advise(o.0.as_ptr()) }
}
impl Drop for Object {
    fn drop(&mut self) {
        unsafe { object_drop(self.0.as_ptr()) }
    }
}
