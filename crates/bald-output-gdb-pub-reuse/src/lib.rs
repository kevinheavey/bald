//! Public-name spans are independent of their CU's current merged offset.
use anyhow::Result;
use bald_binary_read::endian::{ByteOrder, Endian, Le};
use bald_output_gdb_symbols::Pub;
use bald_output_gdb_symbols::units::{EncodedUnits, Units};
use bald_relink_reuse::{Key, Session};

pub struct ReusingUnits<'ctx, 'units, 'data> {
    pub encoded: EncodedUnits<'units, 'data>,
    pub reuse: Option<&'ctx Session>,
}
fn span<'a>(bytes: &'a [u8], entry: &[u8]) -> Option<Pub<'a>> {
    let at = Le::read::<u32>(entry, 0)? as usize;
    let len = Le::read::<u32>(entry, 4)? as usize;
    if len == 0 {
        return None;
    }
    Some(Pub { name: bytes.get(at..at.checked_add(len)?)?, flags: *entry.get(8)?, unit_offset: 0 })
}
/// All spans must refer to the same input before the first symbol is
/// emitted. A late failure would otherwise duplicate symbols on fallback.
struct CheckedSpans<'data, 'cache> {
    source: &'data [u8],
    entries: &'cache [[u8; 9]],
    offset: u64,
}
impl<'data, 'cache> CheckedSpans<'data, 'cache> {
    fn read(source: &'data [u8], bytes: &'cache [u8], relocated: Option<u64>) -> Option<Self> {
        let (head, body) = bytes.split_first_chunk::<8>()?;
        let (entries, remainder) = body.as_chunks::<9>();
        if !remainder.is_empty() || !entries.iter().all(|entry| span(source, entry).is_some()) {
            return None;
        }
        Some(Self { source, entries, offset: relocated.unwrap_or(u64::from_le_bytes(*head)) })
    }

    fn emit(self, mut emit: impl FnMut(Pub<'data>)) {
        for entry in self.entries {
            let mut entry = span(self.source, entry).expect("validated at construction");
            entry.unit_offset = self.offset;
            emit(entry);
        }
    }
}
impl<'a> Units<'a> for ReusingUnits<'_, '_, 'a> {
    fn count(&self) -> usize {
        self.encoded.count()
    }
    fn weight(&self, unit: usize) -> usize {
        self.encoded.weight(unit)
    }
    fn read(&self, unit: usize, mut emit: impl FnMut(Pub<'a>)) -> Result<()> {
        let Some(session) = self.reuse else {
            return self.encoded.read(unit, emit);
        };
        let (source, relocated) = self.encoded.units[unit];
        let mut key = Key::default();
        key.bytes(b"gdb-cu-symbols");
        key.bytes(source);
        key.word(match self.encoded.endian {
            Endian::Little => 0,
            Endian::Big => 1,
        });
        let key = key.finish();
        if let Some(bytes) = session.probe_plan(bald_relink_reuse::PlanPhase::DebugCuSymbols, key)
            && let Some(spans) = CheckedSpans::read(source, &bytes, relocated)
        {
            spans.emit(emit);
            session.accept_plan(bald_relink_reuse::PlanPhase::DebugCuSymbols, key, bytes);
            return Ok(());
        }
        // A pub entry occupies at least seven source bytes. Bound the initial
        // reservation so long names never request a large speculative buffer.
        let mut bytes = Vec::with_capacity(8 + source.len().min(64 << 10) / 7 * 9);
        bytes.resize(8, 0);
        let mut unit_offset = 0;
        let mut eligible = true;
        self.encoded.read(unit, |entry| {
            unit_offset = entry.unit_offset;
            let at = entry.name.as_ptr() as usize - source.as_ptr() as usize;
            if let (Ok(at), Ok(len)) = (u32::try_from(at), u32::try_from(entry.name.len())) {
                let mut span = [0; 9];
                Le::put_at::<u32>(&mut span, 0, at);
                Le::put_at::<u32>(&mut span, 4, len);
                span[8] = entry.flags;
                bytes.extend_from_slice(&span);
            } else {
                eligible = false;
            }
            emit(entry);
        })?;
        Le::put_at::<u64>(&mut bytes, 0, unit_offset);
        if eligible {
            session.record(key, &bytes);
        }
        Ok(())
    }
}

#[test]
fn last_invalid_span_rejects_the_entire_unit() {
    let mut bytes = 12u64.to_le_bytes().to_vec();
    bytes.extend_from_slice(&[0, 0, 0, 0, 2, 0, 0, 0, 1]);
    bytes.extend_from_slice(&[2, 0, 0, 0, 2, 0, 0, 0, 3]);
    assert!(CheckedSpans::read(b"abc", &bytes, None).is_none());
    assert!(CheckedSpans::read(b"abcd", &bytes[..bytes.len() - 1], None).is_none());
    for (relocated, expected) in [(None, 12), (Some(24), 24)] {
        let mut got = Vec::new();
        CheckedSpans::read(b"abcd", &bytes, relocated)
            .unwrap()
            .emit(|entry| got.push((entry.name, entry.unit_offset, entry.flags)));
        assert_eq!(got, [(&b"ab"[..], expected, 1), (&b"cd"[..], expected, 3)]);
    }
}
