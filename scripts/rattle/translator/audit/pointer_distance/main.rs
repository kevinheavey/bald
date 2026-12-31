mod plain;
mod dialect;
mod native;

fn main() {
    let bytes = [0u8; 256];
    let base = std::hint::black_box(bytes.as_ptr());
    let mut zero = 0usize;
    let mut forward = 0usize;
    let mut backward = 0usize;
    for i in 0usize..=256 {
        for j in 0usize..=256 {
            // Include every ordered pair and the one-past pointer.
            // Both operands belong to the same array and are never read.
            let a = unsafe { base.add(i) };
            let b = unsafe { base.add(j) };
            let expected = (j as isize) - (i as isize);
            if unsafe { plain::distance(a, b) } != expected
                || unsafe { dialect::distance(a, b) } != expected
                || unsafe { native::distance(a, b) } != expected
            {
                panic!();
            }
            if i == j {
                zero += 1;
            } else if i < j {
                forward += 1;
            } else {
                backward += 1;
            }
        }
    }
    println!("{zero} {forward} {backward}");
}
