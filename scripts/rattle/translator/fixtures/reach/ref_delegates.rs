pub trait Observe {
    fn count<U: Counter>(&self, how: U) -> usize;
}
pub trait Counter {
    fn change(self, size: usize) -> usize;
}
impl Counter for usize {
    fn change(self, size: usize) -> usize {
        size + self
    }
}
impl Observe for str {
    fn count<U: Counter>(&self, how: U) -> usize {
        how.change(self.len())
    }
}
impl Observe for u8 {
    fn count<U: Counter>(&self, how: U) -> usize {
        how.change(*self as usize)
    }
}
impl<Element: Observe> Observe for [Element] {
    fn count<U: Counter>(&self, how: U) -> usize {
        how.change(self.len() * 3)
    }
}
macro_rules! by_reference {
    (<$($header:tt)+) => {
        impl <$($header)+ {
            #[inline]
            fn count<U: Counter>(&self, how: U) -> usize {
                (**self).count(how)
            }
        }
    };
}
by_reference! { <'input, T> Observe for &'input T where T: ?Sized + Observe }

pub trait Mark: seal::Permit {
    fn increment<'a>(&self, counter: &'a mut usize) -> &'a mut usize;
}
impl Mark for str {
    fn increment<'a>(&self, counter: &'a mut usize) -> &'a mut usize {
        *counter += self.len();
        counter
    }
}
impl<Item> Mark for &Item
where
    Item: Mark + ?Sized,
{
    fn increment<'a>(&self, counter: &'a mut usize) -> &'a mut usize {
        (**self).increment(counter)
    }
}
mod seal {
    pub trait Permit {}
    impl Permit for str {}
    impl<T: Permit + ?Sized> Permit for &T {}
}
