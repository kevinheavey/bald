//! The words a re-placing state (`bald_elf_replace_state::State`) is
//! written in, and what it says of an array of initializers.
use bald_elf_replace_spans::cursor::Area;

/// The bytes written so far.
pub struct Writer(pub Vec<u8>);

impl Writer {
    pub fn u64(&mut self, value: u64) {
        self.0.extend_from_slice(&value.to_le_bytes());
    }
    pub fn bytes(&mut self, bytes: &[u8]) {
        self.u64(bytes.len() as u64);
        self.0.extend_from_slice(bytes);
    }
    pub fn area(&mut self, area: Area) {
        for value in [area.vaddr(), area.offset(), area.used(), area.capacity()] {
            self.u64(value);
        }
    }
}

/// The bytes left to read: `None` from each where they end too soon.
pub struct Reader<'a>(pub &'a [u8]);

impl<'a> Reader<'a> {
    pub fn u64(&mut self) -> Option<u64> {
        let (head, tail) = self.0.split_at_checked(8)?;
        self.0 = tail;
        Some(u64::from_le_bytes(head.try_into().ok()?))
    }
    pub fn bytes(&mut self) -> Option<&'a [u8]> {
        let len = usize::try_from(self.u64()?).ok()?;
        let (head, tail) = self.0.split_at_checked(len)?;
        self.0 = tail;
        Some(head)
    }
    pub fn count(&mut self) -> Option<usize> {
        let count = usize::try_from(self.u64()?).ok()?;
        // Every counted record takes at least eight bytes.
        (count <= self.0.len() / 8).then_some(count)
    }
    pub fn area(&mut self) -> Option<Area> {
        Area::new(self.u64()?, self.u64()?, self.u64()?, self.u64()?)
    }
}

/// Written for what is not known.
const UNTOLD: u64 = u64::MAX;

/// An object's part in an array of initializers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Contribution {
    /// Where the full link put it in the array: none for a patch's.
    pub origin: Option<u64>,
    pub size: u64,
    /// The object's place in the link, by which the parts are ordered: none
    /// for one a priority puts before them.
    pub place: Option<u64>,
}

/// `.init_array` or `.fini_array`, which stays where the full link put it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Array {
    /// Where it is, and the room it has there.
    pub area: Area,
    /// Its size in the full link's file: the cache's placements are in that.
    pub origin_size: u64,
    /// The objects' parts in turn, once a patch laid them out again: until
    /// then they are where the full link put them.
    pub contributions: Option<Vec<Contribution>>,
}

impl Array {
    /// Where the part is now that the full link put at file offset
    /// `offset`: the outer `None` if it put none of this array there, the
    /// inner one if the array no longer has it.
    pub fn now(&self, offset: u64) -> Option<Option<u64>> {
        let origin = offset.checked_sub(self.area.offset()).filter(|&at| at < self.origin_size)?;
        let Some(contributions) = &self.contributions else {
            return Some(Some(self.area.vaddr() + origin));
        };
        let mut at = self.area.vaddr();
        for part in contributions {
            if part.origin == Some(origin) {
                return Some(Some(at));
            }
            at += part.size;
        }
        Some(None)
    }
    pub fn write(&self, writer: &mut Writer) {
        writer.area(self.area);
        writer.u64(self.origin_size);
        // One more than there are, or 0 where none are noted.
        writer.u64(self.contributions.as_ref().map_or(0, |parts| parts.len() as u64 + 1));
        for part in self.contributions.iter().flatten() {
            writer.u64(part.origin.unwrap_or(UNTOLD));
            writer.u64(part.size);
            writer.u64(part.place.unwrap_or(UNTOLD));
        }
    }

    pub fn read(reader: &mut Reader<'_>) -> Option<Self> {
        let told = |value: u64| Some(value).filter(|&value| value != UNTOLD);
        let (area, origin_size, noted) = (reader.area()?, reader.u64()?, reader.u64()?);
        let mut parts = Vec::new();
        // (A count that is not one runs out of words.)
        for _ in 1..noted {
            let (origin, size, place) = (told(reader.u64()?), reader.u64()?, told(reader.u64()?));
            parts.push(Contribution { origin, size, place });
        }
        Some(Self { area, origin_size, contributions: (noted != 0).then_some(parts) })
    }
}

#[test]
fn an_array_is_read_as_written_and_says_where_each_part_is() {
    let area = Area::new(0x1000, 0x800, 24, 160).unwrap();
    let part = |origin, size, place| Contribution { origin, size, place };
    let parts = vec![part(Some(8), 8, None), part(None, 8, Some(3)), part(Some(16), 8, Some(7))];
    for contributions in [None, Some(Vec::new()), Some(parts)] {
        let array = Array { area, origin_size: 24, contributions };
        let mut writer = Writer(Vec::new());
        array.write(&mut writer);
        assert_eq!(Array::read(&mut Reader(&writer.0)), Some(array.clone()));
        assert_eq!(Array::read(&mut Reader(&writer.0[..writer.0.len() - 8])), None);
        let now = [0x7f8, 0x800, 0x808, 0x810, 0x818].map(|offset| array.now(offset));
        let expected = match array.contributions.as_deref() {
            None => [Some(Some(0x1000)), Some(Some(0x1008)), Some(Some(0x1010))],
            Some([]) => [Some(None); 3],
            Some(_) => [Some(None), Some(Some(0x1000)), Some(Some(0x1010))],
        };
        assert_eq!(now, [None, expected[0], expected[1], expected[2], None]);
    }
}
