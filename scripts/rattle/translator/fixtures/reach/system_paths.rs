use nix::NixPath;
use nix::sys::signal::SigHandler;

extern "C" fn handler(sig: i32) {
    assert_eq!(sig, 16);
}
extern "C" fn wide(_: i32, _: *mut nix::libc::siginfo_t, _: *mut nix::libc::c_void) {}

fn main() {
    assert_eq!(nix::unistd::getpid().as_raw() as u32, std::process::id());
    let value = nix::sys::prctl::get_no_new_privs().unwrap();
    assert_eq!(value, nix::sys::prctl::get_no_new_privs().unwrap());
    let path: &[u8] = b"x/\xFF";
    assert!(path.with_nix_path(|s| s.to_bytes() == path).unwrap());
    assert!(b"a\0b".as_slice().with_nix_path(|_| ()).is_err());
    assert_eq!("bin/sh".with_nix_path(|s| s.to_bytes().len()).unwrap(), 6);
    // Exercise the two pointer signatures without registering a handler.
    let f: extern "C" fn(i32) = handler;
    let g: extern "C" fn(i32, *mut nix::libc::siginfo_t, *mut nix::libc::c_void) = wide;
    let first = SigHandler::Handler(f);
    let second = SigHandler::SigAction(g);
    let p = unsafe { core::mem::transmute::<_, *const ()>(f) };
    let q = unsafe { core::mem::transmute::<_, *const ()>(g) };
    assert_eq!(format!("{:?}", first), format!("Handler({:?})", p));
    assert_eq!(format!("{:?}", second), format!("SigAction({:?})", q));
    if let SigHandler::Handler(h) = first {
        h(16)
    } else {
        panic!()
    }
    println!("ok");
}
