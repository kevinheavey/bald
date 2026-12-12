#[kani::proof]
#[kani::unwind(4)]
fn mapped_coordinates_equal_edit_sum() {
    let (start, x): (u32, i64) = kani::any();
    let ends: [u16; 3] = kani::any();
    kani::assume(ends[0] < ends[1] && ends[1] < ends[2]);
    let changes: [i32; 3] = kani::any();
    let mut table = [(0, 0); 3];
    let mut sum = 0i64;
    let mut expected = i128::from(start) + i128::from(x);
    for i in 0..3 {
        sum += i64::from(changes[i]);
        table[i] = (usize::from(ends[i]), sum);
        if i64::from(ends[i]) <= x {
            expected -= i128::from(changes[i]);
        }
    }
    assert_eq!(super::coordinate(start, &table, x).ok(), u64::try_from(expected).ok());
    kani::cover!(x == i64::from(ends[1]) && changes[0] < 0 && changes[1] > 0, "growth followed by deletion");
}
