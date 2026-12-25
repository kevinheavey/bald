//! The PLT of x86-64, for lazy binding. Without IBT, an entry of `.plt` jumps through its word of `.got.plt`, which leads
//! back to the rest of the entry until the loader has filled it. With IBT the program calls entries in `.plt.sec`, and
//! the words first lead to `.plt`. The start of `.plt` then calls the loader.

/// The operand by which an instruction that ends at `next` names `target`.
#[inline]
fn distance(target: u64, next: u64) -> [u8; 4] {
    (target.wrapping_sub(next) as u32).to_le_bytes()
}

/// The start of a `.plt` at `plt`: `push got+8(%rip); jmp *got+16(%rip)`, then nops.
#[inline]
pub fn header(plt: u64, got: u64) -> [u8; 16] {
    let [a, b, c, d] = distance(got.wrapping_add(8), plt.wrapping_add(6));
    let [e, f, g, h] = distance(got.wrapping_add(16), plt.wrapping_add(12));
    [0xff, 0x35, a, b, c, d, 0xff, 0x25, e, f, g, h, 0x90, 0x90, 0x90, 0x90]
}

/// An entry without IBT at `at`: `jmp *slot(%rip); push $index; jmp plt`.
#[inline]
pub fn entry(plt: u64, at: u64, slot: u64, index: u32) -> [u8; 16] {
    let [a, b, c, d] = distance(slot, at.wrapping_add(6));
    let [i, j, k, l] = index.to_le_bytes();
    let [e, f, g, h] = distance(plt, at.wrapping_add(16));
    [0xff, 0x25, a, b, c, d, 0x68, i, j, k, l, 0xe9, e, f, g, h]
}

/// An entry of `.plt.sec` at `at`: `endbr64; jmp *slot(%rip)`, then a nop.
#[inline]
pub fn bound(at: u64, slot: u64) -> [u8; 16] {
    let [a, b, c, d] = distance(slot, at.wrapping_add(10));
    [0xf3, 0x0f, 0x1e, 0xfa, 0xff, 0x25, a, b, c, d, 0x66, 0x0f, 0x1f, 0x44, 0, 0]
}

/// The entry of `.plt` at `at` for one of `.plt.sec`: `endbr64; push $index; jmp plt`, then a nop.
#[inline]
pub fn lazy(plt: u64, at: u64, index: u32) -> [u8; 16] {
    let [i, j, k, l] = index.to_le_bytes();
    let [e, f, g, h] = distance(plt, at.wrapping_add(14));
    [0xf3, 0x0f, 0x1e, 0xfa, 0x68, i, j, k, l, 0xe9, e, f, g, h, 0x66, 0x90]
}

/// Where [`write`] stores bytes, by their place in the file.
pub trait Image {
    fn put<const N: usize>(&mut self, place: usize, bytes: [u8; N]);
    /// The words in little-endian order, one after another.
    fn put_words(&mut self, place: usize, words: [u64; 3]);
    fn put_halves(&mut self, place: usize, words: [u32; 3]);
}

/// Where a section is in memory and in the file.
#[derive(Clone, Copy)]
pub struct Section {
    pub address: u64,
    pub offset: usize,
}

#[derive(Clone, Copy)]
pub struct Plt {
    pub code: Section,
    /// `.plt.sec`, in an image with IBT.
    pub bound: Option<Section>,
    pub got: Section,
    pub relocations: Section,
    /// The address of the dynamic section.
    pub dynamic: u64,
    /// `-z mark-plt`: each relocation names the jump of its entry.
    pub mark: bool,
}

/// `R_X86_64_JUMP_SLOT`
const JUMP_SLOT: u32 = 7;

/// Write the PLT, with its words of `.got.plt` and its relocations. `symbols` gives the number of each entry's dynamic
/// symbol. x32 is `NARROW`: all numbers have to fit in its relocations of 12 bytes.
#[inline]
pub fn write<I: Image, S: Fn(usize) -> u32, const NARROW: bool>(out: &mut I, plt: Plt, count: usize, symbols: S) {
    out.put(plt.got.offset, plt.dynamic.to_le_bytes());
    out.put(plt.code.offset, header(plt.code.address, plt.got.address));
    match plt.bound {
        None => entries::<I, S, false, NARROW>(out, plt, plt.code, count, symbols),
        Some(bound) => entries::<I, S, true, NARROW>(out, plt, bound, count, symbols),
    }
}

/// Write all entries. With IBT, `section` is `.plt.sec`.
#[inline(always)]
fn entries<I: Image, S: Fn(usize) -> u32, const IBT: bool, const NARROW: bool>(
    out: &mut I,
    plt: Plt,
    section: Section,
    count: usize,
    symbols: S,
) {
    let Plt { code, got, relocations, .. } = plt;
    for index in 0..count {
        let number = index as u64;
        let slot = got.address + (3 + number) * 8;
        let at = code.address + 16 + number * 16;
        let place = code.offset + 16 + index * 16;
        // What the word first leads to, and the jump through it.
        let (first, jump) = if IBT {
            let address = section.address + number * 16;
            out.put(section.offset + index * 16, bound(address, slot));
            out.put(place, lazy(code.address, at, index as u32));
            (at, address + 4)
        } else {
            out.put(place, entry(code.address, at, slot, index as u32));
            (at + 6, at)
        };
        out.put(got.offset + (3 + index) * 8, first.to_le_bytes());
        let addend = if plt.mark { jump } else { 0 };
        if NARROW {
            let place = relocations.offset + index * 12;
            out.put_halves(place, [slot as u32, symbols(index) << 8 | JUMP_SLOT, addend as u32]);
        } else {
            let place = relocations.offset + index * 24;
            out.put_words(place, [slot, u64::from(symbols(index)) << 32 | u64::from(JUMP_SLOT), addend]);
        }
    }
}
