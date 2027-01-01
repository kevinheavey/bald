use prefix_pair::pair;

fn main() {
    for who in 0..31u64 {
        let mut values = pair(who, 37 * who + 5);
        assert_eq!(values.len(), 2);
        assert_eq!(values.capacity(), 3);
        assert_eq!(values[0], who);
        assert_eq!(values[1], 37 * who + 5);
        let address = values.as_ptr();
        values.push(41);
        assert_eq!(values.as_ptr(), address);
        assert_eq!(values[2], 41);
    }
    let words = pair(String::from("first"), String::from("second"));
    assert_eq!(words[0], "first");
    assert_eq!(words[1], "second");
    println!("pairs 32");
}
