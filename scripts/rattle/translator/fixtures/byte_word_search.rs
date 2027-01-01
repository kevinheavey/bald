//! Cross both ends of word pairs with each starting alignment and byte.
//! The slow comparison is a driver oracle only. Both implementations
//! under test must execute their original single-member fast path.
use bstr::ByteSlice;

fn check(input: &[u8], set: &[u8], sum: &mut [usize; 3]) {
    let left = input.find_not_byteset(set);
    let right = input.rfind_not_byteset(set);
    assert_eq!(left, input.iter().position(|b| !set.contains(b)));
    assert_eq!(right, input.iter().rposition(|b| !set.contains(b)));
    sum[0] += 1;
    sum[1] += left.map_or(0, |n| n + 1);
    sum[2] += right.map_or(0, |n| n + 1);
}

fn search(input: &mut [u8], x: u8, sum: &mut [usize; 3]) {
    let y = x ^ 0x80;
    let z = x ^ 0x01;
    let end = input.len();
    input.fill(x);
    check(input, &[x], sum);
    check(input, &[], sum);
    if end == 0 {
        return;
    }
    // Change one byte in each position of the shorter searches. Also
    // force both directions to pass over many intact pairs of words.
    if end <= 33 {
        for i in 0..end {
            input[i] = y;
            check(input, &[x], sum);
            input[i] = x;
        }
    }
    for i in [0, end / 2, end - 1] {
        input[i] = z;
        check(input, &[x], sum);
        input[i] = x;
    }
    input[end / 3] = y;
    input[end - 1 - end / 3] = z;
    check(input, &[x], sum);
    check(input, &[x, y], sum);
    check(input, &[x, x, z], sum);
    check(input, &[x, y, z, 0], sum);
    check(input, &[x, x, x, x, x], sum);
}

fn main() {
    let mut storage = [0; 272];
    for x in 0u8..=255 {
        let mut alignments = 0usize;
        for start in 1..=8 {
            storage.fill(x ^ 0xff);
            let mut sum = [0; 3];
            alignments |= 1 << (storage[start..].as_ptr() as usize & 7);
            for n in 0..=34 {
                search(&mut storage[start..start + n], x, &mut sum);
            }
            for n in [47, 48, 49, 63, 64, 65, 127, 128, 129, 255, 256, 257] {
                search(&mut storage[start..start + n], x, &mut sum);
            }
            assert_eq!(sum[0], 1023);
            assert_eq!(storage[start - 1], x ^ 0xff);
            assert_eq!(storage[start + 257], x ^ 0xff);
            println!("{x} {start} {sum:?}");
        }
        assert_eq!(alignments, 255);
    }
}
