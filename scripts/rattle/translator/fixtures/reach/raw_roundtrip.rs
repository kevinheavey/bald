use raw_roundtrip::roundtrip;

fn main() {
    for count in 0..17usize {
        for extra in 0..8usize {
            let mut values = Vec::with_capacity(count + extra);
            for i in 0..count {
                values.push(71 * i + 1);
            }
            let capacity = values.capacity();
            let base = values.as_ptr();
            let mut returned = roundtrip(values);
            assert_eq!(returned.len(), count);
            assert_eq!(returned.capacity(), capacity);
            assert_eq!(returned.as_ptr(), base);
            for i in 0..extra {
                returned.push(71 * (count + i) + 1);
            }
            assert_eq!(returned.as_ptr(), base);
            for i in 0..count + extra {
                assert_eq!(returned[i], 71 * i + 1);
            }
        }
    }
    let mut owned = Vec::with_capacity(5);
    owned.push(String::from("before"));
    let content = owned[0].as_ptr();
    let allocation = owned.as_ptr();
    let mut owned = roundtrip(owned);
    owned.push(String::from("after"));
    assert_eq!(owned.as_ptr(), allocation);
    assert_eq!(owned[0].as_ptr(), content);
    assert_eq!(owned[0], "before");
    assert_eq!(owned[1], "after");
    println!("buffers 137");
}
