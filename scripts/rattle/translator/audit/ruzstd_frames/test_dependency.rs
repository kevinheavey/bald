// The six upstream calls that need the decoder's *development* dependency.
// The test process writes requests to stderr and reads replies on stdin.
// Only these successful round trips are in scope. Any failure in the
// locked Rust zstd peer fails the experiment, including on a short reply.
pub mod stream {
    use std::io::{self, Cursor, Read, Write};

    fn request(operation: u8, input: &[u8]) -> io::Result<Vec<u8>> {
        let mut output = io::stderr().lock();
        output.write_all(&[operation])?;
        output.write_all(&(input.len() as u64).to_le_bytes())?;
        output.write_all(input)?;
        output.flush()?;

        let mut reply = io::stdin().lock();
        let mut size = [0; 8];
        reply.read_exact(&mut size)?;
        let len = u64::from_le_bytes(size);
        assert!(len < 1 << 26);
        let mut result = vec![0; len as usize];
        reply.read_exact(&mut result)?;
        Ok(result)
    }

    pub fn encode_all(input: Cursor<&[u8]>, level: i32) -> io::Result<Vec<u8>> {
        assert_eq!(level, 3);
        assert_eq!(input.position(), 0);
        request(b'E', input.into_inner())
    }

    pub fn copy_decode(input: &[u8], output: &mut Vec<u8>) -> io::Result<()> {
        output.extend_from_slice(&request(b'D', input)?);
        Ok(())
    }
}
