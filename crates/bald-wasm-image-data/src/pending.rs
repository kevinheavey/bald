//! Input data that follows each other in one output segment.
use anyhow::{Context as _, Result};
use bald_wasm_segments::segments::Output;
use std::borrow::Cow;

fn append<'a>(
    segments: &mut Vec<Output<'a>>,
    name: &str,
    address: u64,
    bytes: Cow<'a, [u8]>,
    tls: bool,
    omit_zero: bool,
) -> Result<()> {
    let zero = omit_zero && bytes.iter().all(|&b| b == 0);
    if let Some(last) = segments.last_mut()
        && last.name == name
        && last.runtime.tls == tls
        && last.runtime.index.is_none() == zero
    {
        let offset = usize::try_from(address - last.runtime.address)?;
        let size = offset.checked_add(bytes.len()).context("data segment overflow")?;
        last.runtime.size = size.try_into().context("data segment exceeds 32-bit size")?;
        if !zero {
            last.bytes.to_mut().resize(offset, 0);
            last.bytes.to_mut().extend_from_slice(&bytes);
        }
        return Ok(());
    }
    segments.push(Output {
        name: name.into(),
        runtime: bald_wasm_runtime::runtime::Segment {
            address,
            size: bytes.len().try_into()?,
            tls,
            index: (!zero).then_some(0),
        },
        bytes: if zero { Vec::new().into() } else { bytes },
    });
    Ok(())
}

pub type PendingSegment<'a> = (&'a str, u64, Cow<'a, [u8]>, bool, bool);

/// A layout without pooled strings or common symbols already supplies segments
/// in nondecreasing address order. Coalesce that stream without collecting a
/// second vector. Coalescing errors are deferred until all input relocations
/// have been patched, so relocation errors are reported first.
pub enum Pending<'a> {
    Ordered { output: Vec<Output<'a>>, error: Option<anyhow::Error> },
    Unordered(Vec<PendingSegment<'a>>),
}
impl<'a> Pending<'a> {
    pub fn new(ordered: bool) -> Self {
        if ordered { Self::Ordered { output: Vec::new(), error: None } } else { Self::Unordered(Vec::new()) }
    }
    pub fn push(&mut self, entry: PendingSegment<'a>) {
        match self {
            Self::Ordered { output, error } => {
                if error.is_none() {
                    let (name, address, bytes, tls, omit) = entry;
                    *error = append(output, name, address, bytes, tls, omit).err();
                }
            }
            Self::Unordered(entries) => entries.push(entry),
        }
    }
    pub fn finish(self) -> Result<Vec<Output<'a>>> {
        match self {
            Self::Ordered { output, error } => error.map_or(Ok(output), Err),
            Self::Unordered(mut entries) => {
                entries.sort_by_key(|s| s.1);
                let mut output = Vec::new();
                for (name, address, bytes, tls, omit) in entries {
                    append(&mut output, name, address, bytes, tls, omit)?;
                }
                Ok(output)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ordered_pending_matches_sorted_segments_and_defers_errors() {
        let snapshot = |segments: Vec<Output<'_>>| {
            segments
                .into_iter()
                .map(|s| {
                    (s.name, s.runtime.address, s.runtime.size, s.runtime.tls, s.runtime.index, s.bytes.into_owned())
                })
                .collect::<Vec<_>>()
        };
        for count in [0, 1, 127, 128, 4096] {
            let mut old = Vec::new();
            let mut ordered = Pending::new(true);
            let mut unordered = Pending::new(false);
            let mut address = 17;
            for i in 0..count {
                let name = [".data", ".bss", ".data", ".tdata"][i / 11 % 4];
                let bytes: Cow<'_, [u8]> = vec![if i % 5 == 0 { 0 } else { 3 }; i % 17].into();
                let entry = (name, address, bytes, i / 7 % 2 == 0, i % 3 != 0);
                old.push(entry.clone());
                ordered.push(entry.clone());
                unordered.push(entry);
                address += (i % 17 + i % 3) as u64;
            }
            old.sort_by_key(|s| s.1);
            let mut expected = Vec::new();
            for (name, address, bytes, tls, omit) in old {
                append(&mut expected, name, address, bytes, tls, omit).unwrap();
            }
            let expected = snapshot(expected);
            assert_eq!(snapshot(ordered.finish().unwrap()), expected);
            assert_eq!(snapshot(unordered.finish().unwrap()), expected);
        }
        for ordered in [false, true] {
            let mut pending = Pending::new(ordered);
            pending.push((".data", 0, Cow::Borrowed(&[1]), false, false));
            // Same-name coalescing fails before allocating a wide span.
            pending.push((".data", u64::from(u32::MAX), Cow::Borrowed(&[2]), false, false));
            // Push remains infallible: later relocation failures in the caller
            // can still take precedence before finish reports this error.
            pending.push((".different", u64::from(u32::MAX) + 1, Cow::Borrowed(&[]), false, false));
            assert!(pending.finish().err().unwrap().to_string().contains("data segment"));
        }
    }
}
