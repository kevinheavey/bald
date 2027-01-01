// Run separately, linked against the exact zstd used by the upstream
// Cargo test build. Record every call and answer, including empty inputs.
use std::fs::File;
use std::io::{self, Cursor, Read, Write};

fn main() -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut output = io::stdout().lock();
    let mut trace = File::create("interop.bin")?;
    let mut op = [0];
    while input.read(&mut op)? != 0 {
        if !matches!(op[0], b'D' | b'E') {
            // A panic or unexpected diagnostic from the test.
            io::stderr().write_all(&op)?;
            io::copy(&mut input, &mut io::stderr())?;
            panic!("unexpected output in a zstd stream test");
        }
        let mut length = [0; 8];
        input.read_exact(&mut length)?;
        let size = u64::from_le_bytes(length);
        assert!(size < 1 << 26);
        let mut data = vec![0; size as usize];
        input.read_exact(&mut data)?;
        let answer = if op[0] == b'D' {
            let mut result = Vec::new();
            zstd::stream::copy_decode(data.as_slice(), &mut result)?;
            result
        } else {
            zstd::stream::encode_all(Cursor::new(data.as_slice()), 3)?
        };
        let returned = (answer.len() as u64).to_le_bytes();
        for part in [op.as_slice(), &length, &data, &returned, &answer] {
            trace.write_all(part)?;
        }
        output.write_all(&returned)?;
        output.write_all(&answer)?;
        output.flush()?;
    }
    Ok(())
}
