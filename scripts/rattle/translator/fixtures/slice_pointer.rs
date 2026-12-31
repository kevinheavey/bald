use core::ptr::NonNull as P;
use core::ptr::slice_from_raw_parts_mut as slice;

pub type Segment<T> = P<[T]>;
#[derive(Debug)]
pub struct Failure;
pub fn alloc(p: *mut u8, n: usize) -> Result<P<[u8]>, Failure> {
    let data = P::new(p).ok_or(Failure)?;
    Ok(unsafe { P::new_unchecked(slice(data.as_ptr(), n)) })
}
pub fn parts<T>(p: P<T>, n: usize) -> P<[T]> {
    P::slice_from_raw_parts(p, n)
}
pub fn thin<T>(p: Segment<T>) -> *mut u8 {
    p.as_ptr().cast()
}
pub fn crop<T>(p: Segment<T>) -> *mut T {
    p.as_ptr() as *mut T
}
pub fn convert<T>(s: &mut [T]) -> Segment<T> {
    P::from(s)
}
pub fn read<T>(s: &[T]) -> Segment<T> {
    P::from(s)
}
pub fn convert_implicit<T>(s: &mut [T]) -> Segment<T> {
    s.into()
}
pub fn nested(p: P<u8>, n: usize) -> *mut u32 {
    P::slice_from_raw_parts(p, n).as_ptr().cast::<u32>()
}

pub fn sequential(p: *mut u8, count: &mut usize) -> Segment<u8> {
    unsafe {
        P::new_unchecked(slice(
            {
                *count = *count * 10 + 1;
                p
            },
            {
                *count = *count * 10 + 2;
                77
            },
        ))
    }
}

pub fn execute() {
    use core::mem::{align_of, size_of};
    assert_eq!(size_of::<Segment<u8>>(), 16);
    assert_eq!(align_of::<Segment<u8>>(), 8);
    assert_eq!(size_of::<Option<Segment<u8>>>(), 16);
    assert_eq!(size_of::<Result<Segment<u8>, Failure>>(), 16);
    assert!(alloc(core::ptr::null_mut(), 5).is_err());
    let mut bytes = [4u8; 128];
    let mut count = 0;
    let p = bytes.as_mut_ptr();
    let pointer = sequential(p, &mut count);
    assert_eq!(count, 12);
    assert_eq!(pointer.len(), 77);
    assert_eq!(pointer.cast::<u8>().as_ptr(), p);
    assert_eq!(nested(P::new(p).unwrap(), 17), p.cast());
    for n in 0..=bytes.len() {
        let raw = bytes.as_mut_ptr();
        let mut block = alloc(raw, n).unwrap();
        assert_eq!(block.is_empty(), n == 0);
        assert_eq!(block.len(), n);
        assert_eq!(thin(block), raw);
        assert_eq!(crop(block), raw);
        if n != 0 {
            unsafe {
                block.as_mut()[n - 1] = n as u8;
            }
        }
        assert_eq!(unsafe { block.as_ref() }, &bytes[..n]);
        assert_eq!(convert(&mut bytes[..n]).len(), n);
        assert_eq!(convert_implicit(&mut bytes[..n]).len(), n);
        assert_eq!(read(&bytes[..n]).len(), n);
    }
    for n in [0, 1, 2, 4096, usize::MAX] {
        let a = parts(P::<[u8; 0]>::dangling(), n);
        assert_eq!(a.len(), n);
        assert_eq!(thin(a), P::<u8>::dangling().as_ptr());
        let b = parts(P::<String>::dangling(), n);
        assert_eq!(crop(b), P::<String>::dangling().as_ptr());
        assert_eq!(b.len(), n);
    }
}
