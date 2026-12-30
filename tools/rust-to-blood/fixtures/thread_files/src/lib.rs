//! Threads that share a file.
use std::fs::File;
use std::io::{Read, Seek, SeekFrom, Write};
use std::os::unix::fs::FileExt;

struct Reads<'f> {
    file: &'f File,
    size: usize,
}

impl Reads<'_> {
    fn part(&self, at: u64) -> std::io::Result<Vec<u8>> {
        let mut out = vec![0; self.size];
        self.file.read_exact_at(&mut out, at)?;
        Ok(out)
    }
}

/// Each thread says where it reads.
fn parts(file: &File, starts: &[u64]) -> Vec<Vec<u8>> {
    let reads = Reads { file, size: 3 };
    std::thread::scope(|scope| {
        let reads = &reads;
        let threads: Vec<_> = starts.iter().map(|&at| scope.spawn(move || reads.part(at).unwrap_or_default())).collect();
        threads.into_iter().map(|thread| thread.join().unwrap()).collect()
    })
}

/// These share the place in the file.
fn next_byte(mut file: &File) -> u8 {
    let mut byte = [0];
    file.read_exact(&mut byte).unwrap();
    byte[0]
}

fn sum(mut file: &File) -> u32 {
    file.seek(SeekFrom::Start(0)).unwrap();
    std::thread::scope(|scope| {
        let first = scope.spawn(|| next_byte(file));
        let second = scope.spawn(|| next_byte(file));
        u32::from(first.join().unwrap()) + u32::from(second.join().unwrap())
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn file() -> File {
        let mut file = tempfile::tempfile().unwrap();
        file.write_all(b"abcdefgh").unwrap();
        file
    }

    #[test]
    fn places() {
        assert_eq!(parts(&file(), &[5, 0, 6, 2]), [&b"fgh"[..], b"abc", b"", b"cde"]);
    }

    #[test]
    fn shared_place() {
        assert_eq!(sum(&file()), 195);
    }
}
