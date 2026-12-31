use cleanup::{disarm, release, remainder};
use std::cell::Cell;
use std::mem::ManuallyDrop;

struct Entry<'a>(&'a Cell<usize>, usize);
impl Drop for Entry<'_> {
    fn drop(&mut self) {
        assert_eq!(self.0.get(), self.1);
        self.0.set(self.1 + 1);
    }
}

fn main() {
    for mode in 0..3 {
        let count = Cell::new(0usize);
        let mut entries = ManuallyDrop::new([Entry(&count, 0), Entry(&count, 1), Entry(&count, 2)]);
        unsafe {
            match mode {
                0 => {
                    let p = entries.as_mut_ptr();
                    release(p, 0);
                    assert_eq!(count.get(), 0);
                    release(p, 3);
                }
                1 => {
                    let mut s = &mut entries[..];
                    disarm(&mut s);
                    assert!(s.is_empty());
                }
                _ => {
                    let mut it = entries.iter_mut();
                    remainder(&mut it);
                    assert!(it.next().is_none());
                }
            }
        }
        assert_eq!(count.get(), 3);
    }
    println!("ordered destruction");
}
