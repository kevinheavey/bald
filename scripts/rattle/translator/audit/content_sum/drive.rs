// The selected frame checksum uses exactly the streaming, seed-zero
// XXH64 state. Exercise its full 64-bit result before narrowing.
use core::hash::{BuildHasher, Hasher};
use core::mem::{align_of, size_of};
use twox_hash::{XxHash64, xxhash64::State};

#[inline(never)]
fn whole(seed: u64, data: &[u8]) -> u64 {
    XxHash64::oneshot(seed, data)
}

fn word(data: &[u8]) -> usize {
    u32::from_le_bytes(data[..4].try_into().unwrap()) as usize
}

fn main() {
    let requests = std::fs::read("requests.bin").unwrap();
    let mut input = requests.as_slice();
    let mut result = Vec::new();
    result.extend_from_slice(&(size_of::<XxHash64>() as u64).to_le_bytes());
    result.extend_from_slice(&(align_of::<XxHash64>() as u64).to_le_bytes());
    while !input.is_empty() {
        let seed = u64::from_le_bytes(input[..8].try_into().unwrap());
        let n = word(&input[8..]);
        let split = word(&input[12..]);
        let stride = word(&input[16..]);
        let align = word(&input[20..]);
        assert!(split <= n && stride != 0 && align < 32);
        let data = &input[24..24 + n];
        input = &input[24 + n..];
        let mut storage = vec![0xbd; n + 64];
        let start = 1 + ((align + 31 - (storage.as_ptr() as usize & 31)) & 31);
        let data = {
            let bytes = &mut storage[start..start + n];
            bytes.copy_from_slice(data);
            &*bytes
        };
        let mut h = State::with_seed(seed).build_hasher();
        assert_eq!(h.seed(), seed);
        h.write(&data[..split]);
        let mut other = h.clone();
        assert_eq!(h, other);
        let prefix = h.finish();
        assert_eq!(prefix, whole(seed, &data[..split]));
        h.write(&[]);
        h.write(&data[split..]);
        for chunk in data[split..].chunks(stride) {
            other.write(chunk);
        }
        assert_eq!(h.total_len(), n as u64);
        assert_eq!(other.total_len(), n as u64);
        let value = whole(seed, data);
        assert_eq!(value, h.finish());
        assert_eq!(value, other.finish());
        result.extend_from_slice(&prefix.to_le_bytes());
        result.extend_from_slice(&value.to_le_bytes());
        if n <= 96 {
            let debug = format!("{h:?}");
            result.extend_from_slice(&(debug.len() as u32).to_le_bytes());
            result.extend_from_slice(debug.as_bytes());
        }
        assert_eq!(storage[start - 1], 0xbd);
        assert_eq!(storage[start + n], 0xbd);
    }
    std::fs::write("answers.bin", result.as_slice()).unwrap();
}
