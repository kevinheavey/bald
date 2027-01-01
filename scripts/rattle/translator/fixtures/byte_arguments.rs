//! Call the generic byte APIs explicitly as well as through inference.
//! Other uses of the same type and function names are controls.
use bstr::{B, BStr, ByteSlice, Finder, FinderReverse};

struct Local;
impl Local {
    fn new<T: ?Sized + AsRef<[u8]>>(value: &T) -> usize {
        value.as_ref().len() + 7
    }
}

fn input(bytes: &mut [u8]) -> usize {
    let a = B(bytes).len();
    let b = BStr::new(bytes).len();
    let c = bytes.split_str::<[u8]>(&[]).count();
    if !bytes.is_empty() {
        bytes[0] = bytes[0].wrapping_add(1);
    }
    a + b + c
}

fn run(bytes: &mut Vec<u8>, needle: &[u8]) {
    let view = BStr::new::<[u8]>(needle);
    let again = BStr::new::<BStr>(view);
    let f = Finder::new::<BStr>(again);
    let r = FinderReverse::new::<[u8]>(needle);
    let as_bytes = B::<BStr>;
    let a = B::<str>("\u{fffd}");
    let b = B::<[u8; 3]>(b"a\xffb");
    let c = B::<Vec<u8>>(bytes);
    assert_eq!(as_bytes(view).as_ptr(), needle.as_ptr());
    assert_eq!(f.needle().as_ptr(), needle.as_ptr());
    assert_eq!(r.needle().as_ptr(), needle.as_ptr());
    let i = c.find_iter::<BStr>(view).collect::<Vec<_>>();
    let j = c.rfind_iter::<[u8]>(needle).collect::<Vec<_>>();
    let k = ByteSlice::split_once_str::<BStr>(c, view);
    let x = c.splitn_str::<str>(3, "a").collect::<Vec<_>>();
    let y = c.rsplitn_str::<[u8]>(2, b).collect::<Vec<_>>();
    let z = c.split_str::<BStr>(view).collect::<Vec<_>>();
    assert_eq!(c.find::<&[u8]>(needle), i.first().copied());
    assert_eq!(Local::new::<[u8]>(a), 10);
    println!("{i:?} {j:?} {k:?} {x:?} {y:?} {z:?}");
    let old = bytes.len();
    assert!(input(bytes) >= 2 * old);
}

fn main() {
    let mut bytes = Vec::new();
    for i in 0..64 {
        for needle in [B(""), B(b"a\xff"), B(b"\xffb"), B("ab"), B("aba")] {
            run(&mut bytes, needle);
        }
        bytes.push(b"a\xffb\0aba"[i % 7]);
    }
}
