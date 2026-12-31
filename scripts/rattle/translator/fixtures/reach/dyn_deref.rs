// The owner is one byte. Only a borrowed view needs a vtable.
use core::ops::{Deref as View, DerefMut};

pub trait Register {
    fn get(&self) -> u8;
    fn set(&mut self, value: u8);
    fn address(&self) -> usize;
}

impl Register for u8 {
    fn get(&self) -> u8 {
        *self
    }
    fn set(&mut self, value: u8) {
        *self = value;
    }
    fn address(&self) -> usize {
        core::ptr::from_ref(self) as usize
    }
}

pub struct Owner(u8);

impl View for Owner {
    type Target = dyn Register + Send + Sync + 'static;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl DerefMut for Owner {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

pub fn view(owner: &Owner) -> &(dyn Register + Send + Sync + 'static) {
    &**owner
}

pub fn view_mut(owner: &mut Owner) -> &mut (dyn Register + Send + Sync + 'static) {
    &mut **owner
}

#[test]
fn same_owner() {
    assert_eq!(core::mem::size_of::<Owner>(), 1);
    assert_eq!(core::mem::size_of::<&(dyn Register + Send + Sync)>(), 16);
    let mut o = Owner(0);
    let data = core::ptr::from_ref(&o.0) as usize;
    for value in 0u8..=255 {
        o.set(value);
        assert_eq!(o.0, value);
        assert_eq!(view(&o).get(), value);
        assert_eq!(view(&o).address(), data);
        let m = view_mut(&mut o);
        assert_eq!(m.address(), data);
        m.set(!value);
        assert_eq!(o.get(), !value);
        assert_eq!(o.address(), data);
    }
}
