// Native ELF64 symbol units. The caller handles any extended section indices.
use bald_elf_abi::Sym;

/// Entries ahead of the copy whose names are fetched.
const NAME_AHEAD: usize = 16;

/// One native batch owns exactly one destination per source symbol.
pub(super) struct Batch<'a, 'link> {
    entries: &'a [(Sym, &'link [u8])],
    symbols: &'a mut [Sym],
}

impl<'a, 'link> Batch<'a, 'link> {
    #[inline]
    pub(super) fn new(entries: &'a [(Sym, &'link [u8])], bytes: &'a mut [u8]) -> Self {
        let symbols = bytemuck::cast_slice_mut(bytes);
        assert_eq!(entries.len(), symbols.len());
        Self { entries, symbols }
    }

    pub(super) fn write<const UNNAMED: bool>(self, mut strings: &mut [u8], mut offset: usize) {
        let Self { entries, symbols } = self;
        for (at, (&(mut symbol, name), destination)) in entries.iter().zip(symbols).enumerate() {
            // Names lie scattered through cold input string tables in output
            // order; request a later entry's name while this one copies.
            if let Some((_, ahead)) = entries.get(at + NAME_AHEAD) {
                bald_parallel_write::prefetch_read(*ahead);
            }
            let (output, rest) = strings.split_at_mut(name.len() + 1);
            strings = rest;
            symbol.st_name = if UNNAMED { 0 } else { offset as u32 };
            *destination = symbol;
            copy_name(name, &mut output[..name.len()]);
            output[name.len()] = 0;
            offset += name.len() + 1;
        }
    }

    /// The staged path writes names separately.
    pub(super) fn write_entries<const UNNAMED: bool>(self, mut offset: usize) {
        let Self { entries, symbols } = self;
        for (&(mut symbol, name), destination) in entries.iter().zip(symbols) {
            symbol.st_name = if UNNAMED { 0 } else { offset as u32 };
            *destination = symbol;
            offset += name.len() + 1;
        }
    }
}

#[inline(always)]
pub(super) fn copy_name(source: &[u8], destination: &mut [u8]) {
    let n = source.len();
    if n > 32 {
        let mut at = 0;
        while at + 16 < n {
            destination[at..at + 16].copy_from_slice(&source[at..at + 16]);
            at += 16;
        }
        destination[n - 16..].copy_from_slice(&source[n - 16..]);
    } else if n >= 16 {
        destination[..16].copy_from_slice(&source[..16]);
        destination[n - 16..].copy_from_slice(&source[n - 16..]);
    } else if n >= 8 {
        destination[..8].copy_from_slice(&source[..8]);
        destination[n - 8..].copy_from_slice(&source[n - 8..]);
    } else if n >= 4 {
        destination[..4].copy_from_slice(&source[..4]);
        destination[n - 4..].copy_from_slice(&source[n - 4..]);
    } else if n >= 2 {
        destination[..2].copy_from_slice(&source[..2]);
        destination[n - 2..].copy_from_slice(&source[n - 2..]);
    } else if n == 1 {
        destination[0] = source[0];
    }
}

#[cfg(test)]
mod tests {
    use super::Batch;
    use bald_elf_abi::Sym;
    use bytemuck::Zeroable;
    #[test]
    #[should_panic]
    fn short_batch_cannot_silently_truncate_a_symbol_table() {
        let _ = Batch::new(&[(Sym::zeroed(), b"")], &mut []);
    }
    #[test]
    fn unnamed_units_use_zero_without_changing_the_named_writer() {
        let mut input = Sym::zeroed();
        input.st_info = bald_elf_types::STT_SECTION;
        input.st_shndx = 7;
        input.st_value = 0x1234;
        let mut symbols = [Sym::zeroed()];
        let mut strings = [0xff; 2];
        Batch::new(&[(input, b"")], bytemuck::cast_slice_mut(&mut symbols)).write::<true>(&mut strings[..1], 17);
        assert_eq!((symbols[0].st_name, symbols[0].st_shndx, symbols[0].st_value), (0, 7, 0x1234));
        assert_eq!(strings[0], 0);
        Batch::new(&[(input, b"x")], bytemuck::cast_slice_mut(&mut symbols)).write::<false>(&mut strings, 17);
        let name = symbols[0].st_name;
        assert_eq!(name, 17);
        assert_eq!(&strings, b"x\0");
    }
}
