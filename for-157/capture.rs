pub struct Image<'a> { ptr: *mut u8, len: usize, life: std::marker::PhantomData<&'a mut u8> }

impl Image<'_> {
    pub fn get_mut(&mut self, at: usize) -> Option<&mut u8> {
        if at >= self.len { return None; }
        Some(unsafe { &mut *self.ptr.add(at) })
    }
}

fn one(out: &mut Image<'_>, at: usize) {
    if let Some(slot) = out.get_mut(at) { *slot = 1; }
}

/// The closure captures a writable borrow of a type with a lifetime.
pub fn twice(out: &mut Image<'_>, first: usize) {
    let mut put = |at: usize| one(out, at);
    put(first);
    put(8);
}
