fn main() {
    let mut names = Vec::<u8>::new();
    for &len in LENGTHS {
        names.resize(names.len() + len as usize, b'a');
        names.push(0);
    }
    assert_eq!(measure(&names, ROUNDS), ROUNDS * LENGTHS.len());
}
