//! Length-prefixed binary frames for the private, synchronous plugin session.
use anyhow::{Context, Result, ensure};
use bald_lto_abi::OutputKind;
use std::{
    ffi::c_int,
    io::{Read, Write},
};

pub fn number(out: &mut impl Write, value: usize) -> Result<()> {
    wide(out, value as u64)
}
pub fn wide(out: &mut impl Write, value: u64) -> Result<()> {
    out.write_all(&value.to_le_bytes())?;
    Ok(())
}
pub fn bytes(out: &mut impl Write, value: &[u8]) -> Result<()> {
    number(out, value.len())?;
    out.write_all(value)?;
    Ok(())
}
pub fn strings(out: &mut impl Write, values: &[String]) -> Result<()> {
    number(out, values.len())?;
    for value in values {
        bytes(out, value.as_bytes())?;
    }
    Ok(())
}
pub fn write_output_kind(out: &mut impl Write, kind: OutputKind) -> Result<()> {
    wide(out, kind.plugin_type() as u64)
}
pub fn output_kind(value: usize) -> Result<OutputKind> {
    OutputKind::from_plugin_type(c_int::try_from(value)?).context("invalid plugin output kind")
}
pub fn read_number(input: &mut impl Read) -> Result<usize> {
    usize::try_from(read_wide(input)?).context("isolated LTO value is too large")
}
pub fn read_wide(input: &mut impl Read) -> Result<u64> {
    let mut bytes = [0; 8];
    input.read_exact(&mut bytes).context("reading isolated LTO session")?;
    Ok(u64::from_le_bytes(bytes))
}
pub fn read_bytes(input: &mut impl Read) -> Result<Vec<u8>> {
    let size = read_number(input)?;
    // Bitcode can be large; read only bytes actually supplied by the peer,
    // without reserving an untrusted length before detecting truncation.
    let mut bytes = Vec::new();
    input.take(size as u64).read_to_end(&mut bytes)?;
    ensure!(bytes.len() == size, "truncated isolated LTO frame");
    Ok(bytes)
}
pub fn read_string(input: &mut impl Read) -> Result<String> {
    String::from_utf8(read_bytes(input)?).context("isolated LTO string is not UTF-8")
}
pub fn count(input: &mut impl Read) -> Result<usize> {
    read_number(input)
}
pub fn read_strings(input: &mut impl Read) -> Result<Vec<String>> {
    (0..count(input)?).map(|_| read_string(input)).collect()
}
pub fn write_claims(out: &mut impl Write, inputs: &[(&str, &[u8], bool)]) -> Result<()> {
    number(out, inputs.len())?;
    for &(name, data, known_used) in inputs {
        bytes(out, name.as_bytes())?;
        bytes(out, data)?;
        number(out, usize::from(known_used))?;
    }
    Ok(())
}

/// Both peers write before reading. Even after a plugin error, drain the
/// remaining request so the sender can finish writing and read the error.
/// Never pass later inputs to a failed plugin.
pub fn read_claims(input: &mut impl Read, mut claim: impl FnMut(&str, Vec<u8>, bool) -> Result<()>) -> Result<()> {
    let frames = (0..count(input)?).map(|_| {
        let name = read_string(input)?;
        let data = read_bytes(input)?;
        let used = read_number(input)?;
        ensure!(used <= 1, "invalid isolated LTO use flag");
        Ok((name, data, used != 0))
    });
    drain_batch(Ok(()), frames, |(name, data, used)| claim(&name, data, used))
}

fn drain_batch<T, E>(
    mut result: Result<(), E>,
    frames: impl Iterator<Item = Result<T, E>>,
    mut claim: impl FnMut(T) -> Result<(), E>,
) -> Result<(), E> {
    for frame in frames {
        let frame = frame?;
        if result.is_ok() {
            result = claim(frame);
        }
    }
    result
}

#[cfg(kani)]
mod proofs;

pub fn ready(out: &mut impl Write) -> Result<()> {
    number(out, 0)?;
    out.flush()?;
    Ok(())
}
pub fn response(input: &mut impl Read) -> Result<()> {
    match read_number(input)? {
        0 => {}
        2 => {
            return Err(bald_lto_abi::OnloadFailed {
                path: read_string(input)?,
                status: u32::try_from(read_wide(input)?)? as i32,
            }
            .into());
        }
        _ => anyhow::bail!("isolated LTO plugin: {}", read_string(input)?),
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{
        bytes, number, read_bytes, read_claims, read_number, read_strings, read_wide, response, strings, wide,
        write_claims,
    };

    #[test]
    fn use_flags_and_claim_boundaries_survive_errors() {
        let inputs: [(&str, &[u8], bool); 3] = [("a.a(m)", b"abc", false), ("x y", b"", true), ("z", b"\0z", false)];
        let mut batch = Vec::new();
        write_claims(&mut batch, &inputs).unwrap();
        for len in 0..batch.len() {
            assert!(read_claims(&mut &batch[..len], |_, _, _| Ok(())).is_err());
        }
        let mut invalid = batch.clone();
        let last = invalid.len() - 8;
        invalid[last] = 2;
        assert!(read_claims(&mut invalid.as_slice(), |_, _, _| Ok(())).is_err());
        number(&mut batch, 123).unwrap();
        for failure in 0..=inputs.len() {
            let mut stream = batch.as_slice();
            let mut seen = 0;
            let result = read_claims(&mut stream, |name, data, used| {
                assert_eq!((name, data.as_slice(), used), inputs[seen]);
                seen += 1;
                anyhow::ensure!(seen - 1 != failure, "claim failed");
                Ok(())
            });
            assert_eq!(seen, inputs.len().min(failure + 1));
            assert_eq!(result.is_ok(), failure == inputs.len());
            assert_eq!(read_number(&mut stream).unwrap(), 123);
            assert!(stream.is_empty());
        }
    }

    #[test]
    fn truncated_and_oversized_frames_are_rejected_before_allocating_their_declared_size() {
        let mut frame = Vec::new();
        number(&mut frame, usize::MAX).unwrap();
        assert!(read_bytes(&mut frame.as_slice()).is_err());
        frame.clear();
        bytes(&mut frame, b"abc").unwrap();
        frame.pop();
        assert!(read_bytes(&mut frame.as_slice()).is_err());
    }
    #[test]
    fn abi_sizes_and_onload_errors_survive_the_channel() {
        let mut frame = Vec::new();
        wide(&mut frame, u64::MAX).unwrap();
        assert_eq!(read_wide(&mut frame.as_slice()).unwrap(), u64::MAX);
        frame.clear();
        number(&mut frame, 2).unwrap();
        bytes(&mut frame, b"plugin.so").unwrap();
        wide(&mut frame, u32::MAX as u64).unwrap();
        let error = response(&mut frame.as_slice()).unwrap_err();
        let error = error.downcast_ref::<bald_lto_abi::OnloadFailed>().unwrap();
        assert_eq!(error.path, "plugin.so");
        assert_eq!(error.status, -1);
    }
    #[test]
    fn module_names_and_options_keep_their_exact_boundaries() {
        let names = ["a(b).bc".into(), "option with spaces".into(), String::new()];
        let mut frame = Vec::new();
        strings(&mut frame, &names).unwrap();
        assert_eq!(read_strings(&mut frame.as_slice()).unwrap(), names);
    }
}
