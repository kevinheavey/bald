//! Where wasm-ld meets the symbols of each LTO input in the replayed load
//! order, as keys that compare with `bald_wasm_resolution::link::encounter`.
#![forbid(unsafe_code)]
use bald_wasm_load_order::load_order::BitcodeMet;
use bald_wasm_lto::lto::Lto;
use hashbrown::HashMap;
use std::cmp::Reverse;

/// An encounter key: objects finished by then, then object and symbol.
pub type Met = (usize, Reverse<usize>, usize);
/// Where the replay met each bitcode file, and its parse's stops
/// (Order::bitcode_met and Order::bitcode_suspensions).
pub type Replayed<'x> = (&'x [Option<BitcodeMet>], &'x [Vec<(usize, usize)>]);

pub struct IrPositions<'x, 'a> {
    lto: &'x Lto<'a>,
    bitcode_positions: &'x [(usize, usize)],
    bitcode_met: &'x [Option<BitcodeMet>],
    stops: &'x [Vec<(usize, usize)>],
    /// The first IR definition met of each function, and whether it is weak.
    first: HashMap<&'x [u8], (Met, bool)>,
}

impl<'x, 'a> IrPositions<'x, 'a> {
    /// Without a replay, only command-line files, at `bitcode_positions`,
    /// have a position.
    pub fn new(lto: &'x Lto<'a>, bitcode_positions: &'x [(usize, usize)], (bitcode_met, stops): Replayed<'x>) -> Self {
        let mut positions = Self { lto, bitcode_positions, bitcode_met, stops, first: HashMap::new() };
        let mut first = HashMap::new();
        for ((i, k), name, weak) in lto.input_function_definitions() {
            let Some(at) = positions.met_at(i, k) else { continue };
            let entry = first.entry(name).or_insert((at, weak));
            if at < entry.0 {
                *entry = (at, weak);
            }
        }
        positions.first = first;
        positions
    }

    /// Where input `i` was met: a command-line file among the inputs, an
    /// archive member's where the reference that extracted it is.
    fn file_met(&self, i: usize) -> Option<Met> {
        match self.bitcode_met.get(i).copied().flatten() {
            Some((listed, Some((object, trigger)))) => Some((listed, Reverse(object), trigger)),
            Some((listed, None)) => Some((listed, Reverse(usize::MAX), 0)),
            None => self.bitcode_positions.get(i).map(|p| (p.0, Reverse(usize::MAX), 0)),
        }
    }

    /// Symbol `k` of input `i`: once an earlier symbol of its file extracted
    /// a member, after the objects listed by then (BitcodeFile::parse).
    pub fn met_at(&self, i: usize, k: usize) -> Option<Met> {
        match self.stops.get(i).map_or(&[][..], Vec::as_slice) {
            stops @ [(first, _), ..] if *first < k => (stops.iter().find(|&&(trigger, _)| trigger >= k))
                .map_or_else(|| self.file_met(i), |&(_, listed)| Some((listed, Reverse(usize::MAX), 0))),
            _ => self.file_met(i),
        }
    }

    /// Where wasm-ld meets the prevailing IR definition of `name`.
    pub fn position(&self, name: &str) -> Option<Met> {
        let i = *self.lto.winning_inputs.get(name)?;
        let symbols = self.lto.input_symbols().nth(i)?;
        let defines =
            symbols.iter().position(|(n, flags)| **n == *name.as_bytes() && !matches!(flags & 0x700, 0x400 | 0x500));
        self.met_at(i, defines.unwrap_or(0))
    }

    /// The first IR definition wasm-ld meets of function `name`, and whether
    /// it is weak.
    pub fn holder(&self, name: &str) -> Option<(Met, bool)> {
        self.first.get(name.as_bytes()).copied()
    }

    /// Where wasm-ld first meets an IR reference to `name`.
    pub fn reference(&self, name: &str) -> Option<Met> {
        (self.lto.input_symbols().enumerate())
            .filter_map(|(i, symbols)| {
                let k = symbols.iter().position(|(n, flags)| flags & 0x600 == 0x400 && **n == *name.as_bytes())?;
                self.met_at(i, k)
            })
            .min()
    }
}
