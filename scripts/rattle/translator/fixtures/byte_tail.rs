//! Exercise the verified scalar tail at every valid start, including
//! one-past. A byte above 127 in the skipped prefix must be ignored.
use walk::scan;

fn all(data: &[u8]) -> (usize, usize) {
    let mut sum = 0;
    let mut ends = 0;
    for at in 0..=data.len() {
        let actual = scan(data, at);
        let expected = data[at..].iter().position(|&x| x >= 128).map(|i| i + at).unwrap_or(data.len());
        assert_eq!(actual, expected);
        sum += actual;
        if actual == data.len() {
            ends += 1;
        }
    }
    (sum, ends)
}

fn main() {
    println!("{:?}", all(b""));
    for byte in 0..=255_u8 {
        println!("{byte} {:?}", all(&[byte]));
        for next in 0..=255_u8 {
            println!("{byte} {next} {:?}", all(&[byte, next]));
        }
    }
    let mut buffer = [0x7f; 160];
    for start in 0..16 {
        for length in [7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129] {
            let bytes = &mut buffer[start..start + length];
            let plain = all(bytes);
            let mut sum = 0;
            let mut ends = 0;
            for marker in 0..length {
                bytes[marker] = 0x80;
                bytes[length - 1] = 0xff;
                let (a, b) = all(bytes);
                sum += a;
                ends += b;
                bytes[marker] = 0x7f;
                bytes[length - 1] = 0x7f;
            }
            println!("{start} {length} {plain:?} {sum} {ends}");
        }
    }
}
