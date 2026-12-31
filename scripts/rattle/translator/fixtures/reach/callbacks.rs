use core::any::TypeId;
use core::mem::{align_of, size_of};

struct Pair<'a, T>(&'a T, &'a T);

struct Callbacks {
    width: fn() -> usize,
    identity: fn() -> TypeId,
    select: unsafe fn(Pair<u8>) -> &u8,
    step: fn(u32) -> u32,
}

fn width<T>() -> usize {
    size_of::<T>()
}

fn identity<T: 'static>() -> TypeId {
    TypeId::of::<T>()
}

unsafe fn first(pair: Pair<u8>) -> &u8 {
    pair.0
}

unsafe fn second(pair: Pair<u8>) -> &u8 {
    pair.1
}

fn add(x: u32) -> u32 {
    x.wrapping_add(1)
}

fn subtract(x: u32) -> u32 {
    x.wrapping_sub(1)
}

#[derive(Clone, Copy)]
pub struct Handle(&'static Callbacks);

impl Handle {
    pub fn forward<T: Send + Sync + 'static>() -> Handle {
        let table = &Callbacks { width: width::<T>, identity: identity::<T>, select: first, step: add };
        Handle(table)
    }

    pub fn backward<U>() -> Handle
    where
        U: Send + Sync + 'static,
    {
        let table = &Callbacks { width: width::<U>, identity: identity::<U>, select: second, step: subtract };
        Handle(table)
    }

    #[inline(never)]
    pub fn apply(self, value: u32) -> u32 {
        (self.0.step)(value)
    }

    pub fn choose<'a>(&self, left: &'a u8, right: &'a u8) -> &'a u8 {
        let t = self.0;
        unsafe { (t.select)(Pair(left, right)) }
    }

    pub fn width(self) -> usize {
        (self.0.width)()
    }

    pub fn tag(self) -> TypeId {
        (self.0.identity)()
    }
}

#[test]
fn table_layout_and_targets() {
    fn copyable<T: Copy + Send + Sync>() {}
    copyable::<Handle>();
    assert_eq!(size_of::<Handle>(), size_of::<usize>());
    assert_eq!(align_of::<Handle>(), align_of::<usize>());
    let a = Handle::forward::<u8>();
    let b = Handle::backward::<i8>();
    let c = Handle::backward::<u64>();
    assert_eq!(a.width(), 1);
    assert_eq!(b.width(), 1);
    assert_eq!(c.width(), 8);
    assert!(a.tag() == TypeId::of::<u8>());
    assert!(a.tag() != b.tag());
    assert!(b.tag() == TypeId::of::<i8>());
    assert_eq!(a.apply(u32::MAX), 0);
    assert_eq!(b.apply(0), u32::MAX);
    for x in 0..256u32 {
        let left = x as u8;
        let right = !left;
        let l = a.choose(&left, &right);
        let r = b.choose(&left, &right);
        assert!(core::ptr::eq(l, &left));
        assert!(core::ptr::eq(r, &right));
        assert_eq!(*l, left);
        assert_eq!(*r, right);
        assert_eq!(b.apply(a.apply(x)), x);
    }
}
