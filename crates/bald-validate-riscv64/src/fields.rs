//! Local instruction checks and a monotone map from source offsets to
//! published offsets. This accepts the observed choices of long or short
//! calls after checking their legality, without solving for a layout.
use crate::{Contradiction, Error, Report, Unsupported, compressed};
use bald_validate_elf::{Elf, Rela, Section};
use object::elf;
use std::collections::BTreeMap;

struct Cut {
    start: u64,
    end: u64,
    removed: u64,
}

#[derive(Default)]
pub(super) struct Edits(Vec<Cut>);

impl Edits {
    pub fn removed(&self) -> u64 {
        self.0.last().map_or(0, |cut| cut.removed)
    }

    pub fn translate(&self, offset: u64) -> Result<u64, Error> {
        let i = self.0.partition_point(|cut| cut.end <= offset);
        if self.0.get(i).is_some_and(|cut| cut.start < offset) {
            return Err(Unsupported("symbol boundary inside a shortened field".into()));
        }
        Ok(offset - if i == 0 { 0 } else { self.0[i - 1].removed })
    }
}

struct High {
    reloc: Rela,
    register: u32,
    pc: u64,
    upper: i64,
    used: bool,
}

struct Site<'a> {
    name: &'a [u8],
    addend: i64,
    actual: u64,
    place: u64,
    branch: bool,
}

pub(super) struct Evidence<'a> {
    no_relax: bool,
    compressed: bool,
    sites: Vec<Site<'a>>,
    pub report: Report,
}

pub(super) fn nops(mut bytes: &[u8], compressed: bool) -> bool {
    while !bytes.is_empty() {
        bytes = match bytes {
            [0x13, 0, 0, 0, rest @ ..] => rest,
            [1, 0, rest @ ..] if compressed => rest,
            _ => return false,
        };
    }
    true
}

fn word(bytes: &[u8]) -> u32 {
    u32::from_le_bytes(bytes[..4].try_into().unwrap())
}

fn jump(inst: u32) -> i64 {
    // J-type immediates store bits 20, 10:1, 11, 19:12.
    let bits = ((inst >> 31) << 20) | ((inst >> 20) & 0x7fe) | ((inst >> 9) & 0x800) | (inst & 0xff000);
    i64::from(((bits << 11) as i32) >> 11)
}

fn branch(inst: u32) -> i64 {
    // B-type immediates store bits 12, 10:5, 4:1, 11.
    let bits = ((inst >> 19) & 0x1000) | ((inst >> 20) & 0x7e0) | ((inst >> 7) & 0x1e) | ((inst << 4) & 0x800);
    i64::from(((bits << 19) as i32) >> 19)
}

fn displacement(kind: u32, old: &[u8], new: &[u8]) -> Result<i64, Error> {
    if kind == elf::R_RISCV_BRANCH {
        let op = word(old);
        if op & 0xfe00_0fff != 0x63 || matches!((op >> 12) & 7, 2 | 3) || word(new) & !0xfe00_0f80 != op {
            return Err("invalid conditional branch or register".into());
        }
        Ok(branch(word(new)))
    } else if kind == elf::R_RISCV_JAL {
        let op = word(old);
        if !matches!(op, 0x6f | 0xef) || word(new) & 0xfff != op {
            return Err("invalid JAL instruction".into());
        }
        Ok(jump(word(new)))
    } else {
        compressed::displacement(kind, old, new)
    }
}

fn upper(inst: u32) -> i64 {
    i64::from((inst & 0xffff_f000) as i32)
}

fn imm_i(inst: u32) -> i64 {
    i64::from((inst as i32) >> 20)
}

fn imm_s(inst: u32) -> i64 {
    i64::from(((inst as i32) >> 25) << 5 | ((inst as i32) >> 7) & 31)
}

fn target(pc: u64, delta: i64) -> Result<u64, Error> {
    pc.checked_add_signed(delta).ok_or("RV64 target outside address space".into())
}

fn unchanged(old: &[u8], new: &[u8], from: usize) -> Result<(), Error> {
    if !new.starts_with(old) {
        return Err(Contradiction(format!("ordinary bytes disagree at or after input offset {from:#x}")));
    }
    Ok(())
}

impl<'a> Evidence<'a> {
    pub fn new(no_relax: bool, compressed: bool) -> Self {
        Self { no_relax, compressed, sites: Vec::new(), report: Report::default() }
    }

    fn record(&mut self, obj: &Elf<'a>, r: Rela, place: u64, actual: u64, branch: bool) -> Result<(), Error> {
        let symbol = obj.symbols[r.symbol];
        if symbol.bind != 1 || branch && r.addend != 0 {
            return Err(Unsupported("expected a direct global reference".into()));
        }
        self.sites.push(Site { name: symbol.name, addend: r.addend, actual, place, branch });
        Ok(())
    }

    pub fn finish(self, globals: &crate::symbols::Globals<'_>) -> Result<Report, Error> {
        for site in self.sites {
            let &(address, kind) = globals.get(site.name).ok_or("unresolved RV64 relocation")?;
            if site.branch && kind != 2 {
                return Err(Unsupported("call to a non-function".into()));
            }
            let expected = target(address, site.addend)?;
            if site.actual != expected {
                return Err(Contradiction(format!(
                    "RV64 field at {:#x} for {:?}, expected target {expected:#x}, found {:#x}",
                    site.place,
                    String::from_utf8_lossy(site.name),
                    site.actual
                )));
            }
        }
        Ok(self.report)
    }

    pub fn scan(
        &mut self,
        obj: &Elf<'a>,
        section: Section<'_>,
        address: u64,
        output: &[u8],
        rows: &[Rela],
    ) -> Result<Edits, Error> {
        let mut edits = Edits::default();
        let mut local = Vec::new();
        let unit = if self.compressed { 2 } else { 4 };
        let mut records = rows.iter().copied().peekable();
        let mut highs = BTreeMap::<u64, High>::new();
        let mut before = 0;
        let mut after = 0;
        while let Some(r) = records.next() {
            let start = usize::try_from(r.offset).map_err(|_| Unsupported("field offset".into()))?;
            let plain =
                section.data.get(before..start).ok_or_else(|| Unsupported("overlap or field outside input".into()))?;
            unchanged(plain, &output[after..], before)?;
            after += plain.len();
            let place = address + after as u64;
            let writable = &output[after..];
            let code = section.flags == 6;
            let hint = records.next_if(|next| next.kind == elf::R_RISCV_RELAX && next.offset == r.offset);
            if hint.is_some_and(|h| {
                (h.symbol, h.addend) != (0, 0)
                    || !matches!(
                        r.kind,
                        elf::R_RISCV_CALL
                            | elf::R_RISCV_CALL_PLT
                            | elf::R_RISCV_PCREL_HI20
                            | elf::R_RISCV_PCREL_LO12_I
                            | elf::R_RISCV_PCREL_LO12_S
                    )
            }) {
                return Err(Unsupported("invalid RELAX marker".into()));
            }
            let width = match r.kind {
                elf::R_RISCV_ALIGN if code && r.addend > 0 => {
                    usize::try_from(r.addend).map_err(|_| Unsupported("alignment".into()))?
                }
                elf::R_RISCV_CALL | elf::R_RISCV_CALL_PLT if code => 8,
                elf::R_RISCV_RVC_BRANCH | elf::R_RISCV_RVC_JUMP if code && self.compressed => 2,
                elf::R_RISCV_PCREL_HI20
                | elf::R_RISCV_PCREL_LO12_I
                | elf::R_RISCV_PCREL_LO12_S
                | elf::R_RISCV_BRANCH
                | elf::R_RISCV_JAL
                    if code =>
                {
                    4
                }
                elf::R_RISCV_64 if !code => 8,
                kind => return Err(Unsupported(format!("RV64 relocation {kind}"))),
            };
            let old = section.data[start..].get(..width).ok_or_else(|| Unsupported("incomplete RV64 field".into()))?;
            if !start.is_multiple_of(if code { unit } else { 8 }) {
                return Err(Unsupported("misaligned input relocation".into()));
            }
            let size = match r.kind {
                elf::R_RISCV_ALIGN => {
                    let align = width as u64 + unit as u64;
                    if r.symbol != 0 || !align.is_power_of_two() || align > section.align || !nops(old, self.compressed)
                    {
                        return Err(Unsupported("invalid RV64 alignment relocation".into()));
                    }
                    let needed = (place.wrapping_neg() % align) as usize;
                    if needed > width || writable.get(..needed).is_none_or(|b| !nops(b, self.compressed)) {
                        return Err(Contradiction(format!("invalid alignment at {place:#x}")));
                    }
                    self.report.alignments += 1;
                    needed
                }
                elf::R_RISCV_CALL | elf::R_RISCV_CALL_PLT
                    if writable.first().is_some_and(|b| b & 0x7f == 0x6f)
                        || self.compressed && compressed::jump_prefix(writable) =>
                {
                    if hint.is_none() || self.no_relax {
                        return Err("unpermitted call relaxation".into());
                    }
                    self.report.calls_shortened += 1;
                    if compressed::jump_prefix(writable) { 2 } else { 4 }
                }
                _ => width,
            };
            let new = writable.get(..size).ok_or("truncated RV64 field")?;
            if size != width {
                edits.0.push(Cut {
                    start: r.offset,
                    end: r.offset + width as u64,
                    removed: edits.removed() + (width - size) as u64,
                });
            }
            match r.kind {
                elf::R_RISCV_ALIGN => {}
                elf::R_RISCV_BRANCH | elf::R_RISCV_JAL | elf::R_RISCV_RVC_BRANCH | elf::R_RISCV_RVC_JUMP => {
                    let actual = target(place, displacement(r.kind, old, new)?)?;
                    let symbol = obj.symbols[r.symbol];
                    if symbol.bind != 0 {
                        self.record(obj, r, place, actual, true)?;
                    } else {
                        if (symbol.kind, symbol.section, symbol.size, r.addend) != (0, r.section, 0, 0)
                            || symbol.value >= section.size
                            || !symbol.value.is_multiple_of(unit as u64)
                        {
                            return Err(Unsupported("expected local branch label".into()));
                        }
                        local.push((symbol.value, actual));
                    }
                }
                elf::R_RISCV_CALL | elf::R_RISCV_CALL_PLT => {
                    let delta = call(old, new)?;
                    self.record(obj, r, place, target(place, delta)?, true)?;
                }
                elf::R_RISCV_PCREL_HI20 => {
                    let op = word(old);
                    let register = op >> 7 & 31;
                    if op & !0xf80 != 0x17 || register == 0 || word(new) & 0xfff != op {
                        return Err("invalid AUIPC high instruction".into());
                    }
                    highs
                        .insert(r.offset, High { reloc: r, register, pc: place, upper: upper(word(new)), used: false });
                }
                elf::R_RISCV_PCREL_LO12_I | elf::R_RISCV_PCREL_LO12_S => {
                    let anchor = obj.symbols[r.symbol];
                    let hi = highs
                        .get_mut(&anchor.value)
                        .filter(|_| {
                            (anchor.bind, anchor.kind, anchor.section, anchor.size, r.addend) == (0, 0, r.section, 0, 0)
                        })
                        .ok_or_else(|| Unsupported("LO12 must name the exact HI20 instruction".into()))?;
                    let offset = low(r.kind, word(old), word(new), hi.register)?;
                    self.record(obj, hi.reloc, place, target(hi.pc, hi.upper + offset)?, false)?;
                    hi.used = true;
                }
                _ => {
                    if old != [0; 8] {
                        return Err(Unsupported("nonzero input pointer".into()));
                    }
                    self.record(obj, r, place, u64::from_le_bytes(new.try_into().unwrap()), false)?;
                }
            }
            if r.kind != elf::R_RISCV_ALIGN {
                self.report.fields += 1;
            }
            before = start + width;
            after += size;
        }
        if highs.values().any(|h| !h.used) {
            return Err(Unsupported("unpaired HI20".into()));
        }
        unchanged(&section.data[before..], &output[after..], before)?;
        for (offset, observed) in local {
            if address + edits.translate(offset)? != observed {
                return Err("wrong local branch target".into());
            }
        }
        Ok(edits)
    }
}

fn call(old: &[u8], new: &[u8]) -> Result<i64, Error> {
    // Normal calls use ra throughout, tail calls use t1 and discard the link.
    let rd = match (word(old), word(&old[4..])) {
        (0x97, 0x80e7) => 1,
        (0x317, 0x30067) => 0,
        _ => return Err(Unsupported("expected AUIPC and JALR".into())),
    };
    if new.len() == 2 {
        if rd != 0 {
            return Err("C.J cannot preserve a link register".into());
        }
        return Ok(compressed::jump(u16::from_le_bytes(new.try_into().unwrap())));
    }
    if new.len() == 4 {
        if word(new) & 0xfff != 0x6f | rd << 7 {
            return Err("relaxed JAL changes link register".into());
        }
        return Ok(jump(word(new)));
    }
    let low = word(&new[4..]);
    if word(new) & 0xfff != word(old) || low & 0xfffff != word(&old[4..]) {
        return Err("changed AUIPC or JALR registers".into());
    }
    Ok(upper(word(new)) + imm_i(low))
}

fn low(kind: u32, old: u32, new: u32, register: u32) -> Result<i64, Error> {
    if old >> 15 & 31 != register {
        return Err(Unsupported("LO12 base differs from HI20 destination".into()));
    }
    let store = kind == elf::R_RISCV_PCREL_LO12_S;
    let opcode = old & 0x707f;
    let mask = if store { 0xfe00_0f80 } else { 0xfff0_0000 };
    if old & mask != 0
        || if store { !matches!(opcode, 0x2023 | 0x3023) } else { !matches!(opcode, 0x13 | 0x2003 | 0x3003 | 0x6003) }
    {
        return Err(Unsupported("unexpected LO12 instruction".into()));
    }
    if new & !mask != old {
        return Err("changed LO12 instruction or register".into());
    }
    Ok(if store { imm_s(new) } else { imm_i(new) })
}

#[cfg(test)]
mod tests {
    use super::{Cut, Edits, branch, imm_i, imm_s, jump, upper};

    #[test]
    fn displacement_boundaries_and_negative_low_parts() {
        assert_eq!(branch(0x7e00_0fe3), 4094);
        assert_eq!(branch(0x8000_0063), -4096);
        assert_eq!(branch(0xfe00_0fe3), -2);
        assert_eq!(jump(0x7fff_f06f), (1 << 20) - 2);
        assert_eq!(jump(0x8000_006f), -(1 << 20));
        assert_eq!(jump(0xffff_f06f), -2);
        assert_eq!(imm_i(0x7ff0_0013), 2047);
        assert_eq!(upper(0x1017) + imm_i(0x8000_0013), 2048);
        assert_eq!(imm_s(0x8000_2023), -2048);
        assert_eq!(imm_s(0xfe00_2fa3), -1);
        assert_eq!(upper(0x8000_0017) + imm_s(0x8000_2023), -(1 << 31) - 2048);
        assert_eq!(upper(0x7fff_f017) + imm_s(0x7e00_2fa3), (1 << 31) - 2049);
    }

    #[test]
    fn boundaries_move_monotonically_except_inside_rewritten_fields() {
        let map = Edits(vec![Cut { start: 0, end: 8, removed: 4 }, Cut { start: 16, end: 28, removed: 12 }]);
        for (old, new) in [(0, 0), (8, 4), (16, 12), (28, 16), (32, 20)] {
            assert_eq!(map.translate(old).unwrap(), new);
        }
        assert!(map.translate(4).is_err());
        assert!(map.translate(24).is_err());
    }

    // Map each successive bit of the signed displacement in halfwords
    // to its instruction bit, following the RISC-V J/B/CJ/CB formats.
    // Enumerate the entire immediate domain at fixed opcodes/registers.
    #[test]
    fn all_direct_displacements() {
        use object::elf;
        let formats: [(u32, u32, &[u32]); 4] = [
            (elf::R_RISCV_JAL, 0xef, &[21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 20, 12, 13, 14, 15, 16, 17, 18, 19, 31]),
            (elf::R_RISCV_BRANCH, 0x0020_9063, &[8, 9, 10, 11, 25, 26, 27, 28, 29, 30, 7, 31]),
            (elf::R_RISCV_RVC_JUMP, 0xa001, &[3, 4, 5, 11, 2, 7, 6, 9, 10, 8, 12]),
            (elf::R_RISCV_RVC_BRANCH, 0xe101, &[3, 4, 10, 11, 2, 5, 6, 12]),
        ];
        for (kind, base, bits) in formats {
            let width = if bits.len() < 12 { 2 } else { 4 };
            let bound = 1i64 << (bits.len() - 1);
            for halfwords in -bound..bound {
                let mut encoded = base;
                for (i, dst) in bits.iter().enumerate() {
                    encoded |= ((halfwords as u32 >> i) & 1) << dst;
                }
                let actual = super::displacement(kind, &base.to_le_bytes()[..width], &encoded.to_le_bytes()[..width]);
                assert_eq!(actual.unwrap(), halfwords * 2);
            }
        }
    }

    // Four consecutive call slots, each retained, shortened to JAL or
    // shortened to C.J. Construct the explicit map byte by byte, including
    // the rule that no label may land inside a rewritten instruction.
    #[test]
    fn all_four_call_schedules() {
        for mut plan in 0..81 {
            let mut map = Edits::default();
            let mut output = 0;
            let mut reference = Vec::new();
            for start in [0, 8, 16, 24] {
                let kept = [8, 4, 2][plan % 3];
                plan /= 3;
                for byte in 0..8 {
                    reference.push((byte == 0 || kept == 8).then_some(output + byte));
                }
                output += kept;
                if kept < 8 {
                    map.0.push(Cut { start, end: start + 8, removed: map.removed() + (8 - kept) });
                }
            }
            reference.push(Some(output));
            for (i, expected) in reference.into_iter().enumerate() {
                assert_eq!(map.translate(i as u64).ok(), expected);
            }
        }
    }
}
