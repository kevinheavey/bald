//! Incremental WebAssembly without input data or a start section.
//! The caller separately checks regular contents and individual body slots.
use crate::Error;
use wasmparser::{Parser, Payload};

const BAD: &str = "wrong incremental Wasm section layout";

// The code section and following reserve take the smallest quarter-power
// step covering 25% headroom plus 64 KiB. Include the six-byte section
// header. The length read by wasmparser is bounded by u32::MAX.
fn code_span(payload: u32) -> u64 {
    let used = u64::from(payload) + 6;
    let needed = used + used / 4 + 65536;
    (14..=30)
        .flat_map(|shift| (4..=7).map(move |units| (units as u64) << shift))
        .find(|&size| size >= needed)
        .expect("all u32 section sizes fit")
}

pub(crate) fn check(image: &[u8], gc: bool) -> Result<(), Error> {
    let bad = || Error::Contradiction(BAD.into());
    let mut end = 8;
    let mut position = 0;
    let mut after_code = 0u64;
    for payload in Parser::new(0).parse_all(image) {
        let p = payload.map_err(|e| Error::Contradiction(e.to_string()))?;
        let Some((id, range)) = p.as_section() else { continue };
        // Without GC output::read also requires a stack-pointer global.
        if !gc && position == 3 && id == 6 {
            end = range.end;
            continue;
        }
        // Fixed-width five-byte unsigned sizes allow in-place updates.
        if (4..=8).contains(&position) && range.start.checked_sub(end) != Some(6) {
            return Err(bad());
        }
        match (position, id) {
            (0, 1) | (1, 3) | (2, 5) | (3, 7) => {}
            (4 | 6 | 8, 0) => {
                let Payload::CustomSection(c) = p else { return Err(bad()) };
                let expected = match position {
                    4 => 4096,
                    6 => after_code.checked_sub(c.data_offset()).ok_or_else(bad)?,
                    _ => 65537, // 64 KiB plus 25% of the five-byte empty data count
                };
                if c.name() != "bald.room"
                    || c.data_offset() - range.start != 10
                    || c.data().len() as u64 != expected
                    || c.data().iter().any(|&b| b != 0)
                {
                    return Err(Error::Contradiction(format!("invalid bald.room at {end:#x}")));
                }
            }
            (5, 10) => {
                let size = u32::try_from(range.end - range.start).map_err(|_| bad())?;
                after_code = end.checked_add(code_span(size)).ok_or_else(bad)?;
            }
            (7, 11) => {
                if image.get(range.start as usize..range.end as usize) != Some(&[0x80, 0x80, 0x80, 0x80, 0]) {
                    return Err(Error::Contradiction("expected padded empty Wasm data count".into()));
                }
            }
            (9.., 0) => {
                let Payload::CustomSection(c) = p else { return Err(bad()) };
                if !matches!((position, c.name()), (9, "name") | (10.., "producers" | "target_features")) {
                    return Err(bad());
                }
            }
            _ => return Err(bad()),
        }
        position += 1;
        end = range.end;
    }
    if position < 10 || end != image.len() as u64 {
        return Err(bad());
    }
    Ok(())
}

#[test]
fn reserve_changes_at_the_first_payload_whose_framed_target_exceeds_the_step() {
    // Measured with 185, 201 and 217 definitions around this boundary.
    assert_eq!(code_span(13101), 81920);
    assert_eq!(code_span(13102), 98304);
    assert_eq!(code_span(u32::MAX), 6 << 30);
}
