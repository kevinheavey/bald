mod handles;

use core::ptr::NonNull;
use handles::Lens;

trait Access {
    fn read(&self) -> u32;
    fn set(&mut self, value: u32);
}

struct Number(u32);

impl Access for Number {
    fn read(&self) -> u32 {
        self.0
    }
    fn set(&mut self, value: u32) {
        self.0 = value;
    }
}

// Safety: the caller provides a non-null pointer and chooses the lifetime.
unsafe fn erase<'a, T: Access + 'static>(p: *mut T) -> Lens<'a, dyn Access + 'static> {
    Lens::wrap(unsafe { NonNull::new_unchecked(p) })
}

fn read(n: &Number) -> &dyn Access {
    unsafe { erase(n as *const Number as *mut Number).load() }
}

fn edit(n: &mut Number) -> &mut dyn Access {
    unsafe { erase(n as *mut Number).exclusive().update() }
}

#[test]
fn round_trip() {
    use core::mem::{align_of, size_of};
    type Object = Lens<'static, dyn Access + 'static>;
    assert_eq!(size_of::<Object>(), 2 * size_of::<usize>());
    assert_eq!(align_of::<Object>(), align_of::<usize>());
    assert_eq!(size_of::<Lens<Number>>(), size_of::<usize>());
    let mut n = Number(5);
    assert_eq!(read(&n).read(), 5);
    for i in 0..256u32 {
        edit(&mut n).set(i);
        assert_eq!(n.0, i);
        assert_eq!(read(&n).read(), i);
    }
    let thin = Lens::borrow(&n);
    assert!(core::ptr::eq(unsafe { thin.load() }, &n));
}
