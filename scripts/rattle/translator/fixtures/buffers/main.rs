use buffers::{array, resize, view};
use core::cell::Cell;

struct Count<'a>(&'a Cell<u32>);
impl Drop for Count<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

fn main() {
    for n in [0, 32767, 32768, 32769] {
        let mut input = vec![19u16; n].into_boxed_slice();
        if n > 0 {
            input[n - 1] = 31;
        }
        let original = input.as_ptr();
        match array(input) {
            Ok(owned) => {
                assert_eq!(n, 32768);
                assert!(owned.as_ptr() == original);
                assert_eq!(owned[0], 19);
                assert_eq!(owned[n - 1], 31);
            }
            Err(old) => {
                assert!(n != 32768);
                assert!(old.as_ptr() == original);
                assert_eq!(old.len(), n);
                if n > 0 {
                    assert_eq!(old[n - 1], 31);
                }
            }
        }
    }

    let empty = Vec::<u128>::new().into_boxed_slice();
    let ptr = empty.as_ptr();
    let result = resize::<u128, 0>(empty).unwrap();
    assert!(result.as_ptr() == ptr);
    let zst = vec![(); 7].into_boxed_slice();
    let bad = resize::<(), 8>(zst).err().unwrap();
    assert_eq!(bad.len(), 7);
    assert_eq!(resize::<(), 7>(bad).unwrap().len(), 7);

    let drops = Cell::new(0);
    let input = vec![Count(&drops), Count(&drops), Count(&drops)].into_boxed_slice();
    let original = input.as_ptr();
    let old = resize::<_, 4>(input).err().unwrap();
    assert!(old.as_ptr() == original);
    let ok = resize::<_, 3>(old).ok().unwrap();
    assert!(ok.as_ptr() == original);
    assert_eq!(drops.get(), 0);
    drop(ok);
    assert_eq!(drops.get(), 3);

    let mut words = [77u8, 2, 3, 4, 5, 99];
    assert!(view(&mut words[..0]).is_empty());
    let original = words[1..].as_ptr();
    let cells = view(&mut words[1..5]);
    assert!(cells.as_ptr().cast::<u8>() == original);
    assert_eq!(cells.len(), 4);
    let dst = &cells[1..];
    for i in 0..3 {
        dst[i].set(cells[i].get() * 2);
    }
    assert!(words == [77, 2, 4, 8, 16, 99]);
    println!("array and cell conversions");
}
