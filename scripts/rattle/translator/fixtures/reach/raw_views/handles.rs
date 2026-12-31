use core::marker::PhantomData;
use core::ptr::NonNull;

#[repr(transparent)]
pub struct Lens<'b, W: ?Sized> {
    pub inner: NonNull<W>,
    lease: PhantomData<&'b W>,
}

impl<'b, W: ?Sized> Copy for Lens<'b, W> {}
impl<'b, W: ?Sized> Clone for Lens<'b, W> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<'b, W: ?Sized> Lens<'b, W> {
    pub fn borrow(value: &'b W) -> Self {
        Self { inner: NonNull::from(value), lease: PhantomData }
    }

    pub fn wrap(inner: NonNull<W>) -> Self {
        Self { inner, lease: PhantomData }
    }

    pub fn exclusive(self) -> Change<'b, W> {
        Change { inner: self.inner, lease: PhantomData }
    }

    // The caller owns the shared borrow for this exact address and lifetime.
    pub unsafe fn load(self) -> &'b W {
        unsafe { &*self.inner.as_ptr() }
    }
}

#[repr(transparent)]
pub struct Change<'a, V>
where
    V: ?Sized,
{
    pub inner: NonNull<V>,
    lease: PhantomData<&'a mut V>,
}

impl<'a, V> Copy for Change<'a, V> where V: ?Sized {}
impl<'a, V> Clone for Change<'a, V>
where
    V: ?Sized,
{
    fn clone(&self) -> Self {
        *self
    }
}

impl<'a, V> Change<'a, V>
where
    V: ?Sized,
{
    // The caller owns the unique borrow for this exact address and lifetime.
    pub unsafe fn update(self) -> &'a mut V {
        unsafe { &mut *self.inner.as_ptr() }
    }
}
