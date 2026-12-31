//! Whether two objects' copies of a COMDAT group are the same.
use bald_elf_replace_eh::Fde;
use bald_elf_replace_elf::Rela;
use bald_elf_replace_object::{Group, Object};
use bald_elf_types::{
    EM_AARCH64, EM_X86_64, R_AARCH64_ABS64, R_AARCH64_ADD_ABS_LO12_NC, R_AARCH64_ADR_PREL_PG_HI21, R_X86_64_32,
    R_X86_64_32S, R_X86_64_64, R_X86_64_PC32, SHF_ALLOC, SHF_EXECINSTR, SHF_MERGE, SHF_STRINGS, SHF_WRITE, SHT_NOBITS,
    SHT_PROGBITS, STB_LOCAL,
};
use rustc_hash::FxHashMap;
use std::cell::OnceCell;

/// What a relocation of a copy refers to.
#[derive(PartialEq)]
enum Target<'a> {
    Global(&'a [u8], i64),
    /// A place in a section of the group, by its position among them.
    Member(usize, u64, u8, i64),
    /// A constant of the object, which is in no group. It has to be a text.
    Constant(usize, usize),
    /// The exception table of a function, in a section that is in no group.
    Table(usize, usize),
}

/// An object whose copies are compared, with what that needs of the whole object, read once.
pub struct Copies<'o, 'a> {
    object: &'o Object<'a>,
    /// Its first COMDAT group of each signature.
    groups: FxHashMap<&'a [u8], &'o Group<'a>>,
    /// The global names that it defines, each with the signature of the group in which the first definition is.
    defined: FxHashMap<&'a [u8], Option<&'a [u8]>>,
    /// Where each constant that the object refers to starts, and whether that is exact.
    starts: OnceCell<Vec<(usize, usize, bool)>>,
    frames: OnceCell<Option<Frames>>,
}

/// Whether the copies `a` and `b` have of the group `signature` are the same
/// to a link: loaded sections of the same names, bytes and relocations, each
/// against the same global name, place in the group, or text, and the same
/// unwind records.
pub fn copy(par: &bald_par::Par, mine: &Copies<'_, '_>, theirs: &Copies<'_, '_>, signature: &[u8]) -> bool {
    mine.same_copy(par, theirs, signature)
}

/// Whether the definitions that two objects have of the global `name` are in copies of one group that are the same.
pub fn definition(par: &bald_par::Par, mine: &Copies<'_, '_>, theirs: &Copies<'_, '_>, name: &[u8]) -> bool {
    let here = mine.signature(name);
    here.is_some_and(|here| Some(here) == theirs.signature(name) && mine.same_copy(par, theirs, here))
}

fn target<'a>(object: &Object<'a>, sections: &[usize], section: usize, rela: &Rela) -> Option<Target<'a>> {
    let symbol = object.symbols.get(rela.sym as usize)?;
    let member = sections.iter().position(|&section| symbol.in_section() && section == symbol.shndx as usize);
    Some(match member {
        _ if symbol.binding() != STB_LOCAL => Target::Global(object.symbol_name(rela.sym as usize), rela.addend),
        Some(member) => Target::Member(member, symbol.value, symbol.kind(), rela.addend),
        None if object.section_name(section) == b".eh_frame" => {
            let (of, at) = table(object, rela)?;
            Target::Table(of, at)
        }
        None => match constant(object, section, rela)? {
            (of, at, true) => Target::Constant(of, at),
            (.., false) => return None,
        },
    })
}

/// The exception table that a relocation of an unwind record refers to, if it is outside of all groups.
fn table(object: &Object<'_>, rela: &Rela) -> Option<(usize, usize)> {
    let symbol = object.symbols.get(rela.sym as usize).filter(|symbol| symbol.in_section())?;
    let of = symbol.shndx as usize;
    let outside = object.group_of.get(of).copied().flatten().is_none();
    let at = usize::try_from(symbol.value.checked_add_signed(rela.addend)?).ok()?;
    (outside && object.section_name(of).starts_with(b".gcc_except_table")).then_some((of, at))
}

/// The section outside of all groups and the offset in it that a relocation of `section` refers to by a local symbol, if
/// that is in constant data, and whether the offset is exact. An x86-64 instruction with an operand after the address
/// refers to some bytes further on, which its relocation does not tell from others. `lea` has no such operand.
fn constant(object: &Object<'_>, section: usize, rela: &Rela) -> Option<(usize, usize, bool)> {
    let symbol = object.symbols.get(rela.sym as usize)?;
    let of = symbol.shndx as usize;
    let to = object.elf.sections.get(of).filter(|_| symbol.in_section() && symbol.binding() == STB_LOCAL)?;
    let flags = to.flags & (SHF_ALLOC | SHF_WRITE | SHF_EXECINSTR);
    if to.kind != SHT_PROGBITS || flags != SHF_ALLOC || object.group_of.get(of).copied().flatten().is_some() {
        return None;
    }
    let (more, exact) = match (object.elf.header.machine, rela.kind) {
        (EM_X86_64, R_X86_64_64 | R_X86_64_32 | R_X86_64_32S)
        | (EM_AARCH64, R_AARCH64_ABS64 | R_AARCH64_ADR_PREL_PG_HI21 | R_AARCH64_ADD_ABS_LO12_NC) => (0, true),
        (EM_X86_64, R_X86_64_PC32) => {
            let opcode = usize::try_from(rela.offset).ok().and_then(|at| at.checked_sub(2));
            (4, opcode.and_then(|at| object.elf.bytes(section)?.get(at)) == Some(&0x8d))
        }
        _ => (0, false),
    };
    let at = symbol.value.checked_add_signed(rela.addend.checked_add(more)?)?;
    Some((of, usize::try_from(at).ok()?, exact))
}

/// The unwind records of an object.
struct Frames {
    /// Each with the section of its function and the one that it is in, in order.
    records: Vec<(usize, usize, Fde)>,
    /// The relocations of each section with records or tables, in order.
    relocations: Vec<(usize, Rela)>,
    /// Where each exception table that is outside of all groups starts.
    tables: Vec<(usize, usize)>,
}

impl<'o, 'a> Copies<'o, 'a> {
    pub fn of(object: &'o Object<'a>) -> Self {
        let mut groups = FxHashMap::default();
        for group in object.groups.iter().filter(|group| group.comdat) {
            groups.entry(group.signature).or_insert(group);
        }
        let mut defined = FxHashMap::default();
        let symbols = object.symbols.iter().enumerate();
        for (i, symbol) in symbols.filter(|(_, symbol)| symbol.binding() != STB_LOCAL && symbol.in_section()) {
            defined.entry(object.symbol_name(i)).or_insert_with(|| {
                let group = object.group_of.get(symbol.shndx as usize).copied().flatten()?;
                object.groups.get(group).map(|group| group.signature)
            });
        }
        Self { object, groups, defined, starts: OnceCell::new(), frames: OnceCell::new() }
    }

    /// Whether the object defines the global `name`.
    pub fn defines(&self, name: &[u8]) -> bool {
        self.defined.contains_key(name)
    }

    /// The signature of the group in which the object defines the global `name`.
    fn signature(&self, name: &[u8]) -> Option<&'a [u8]> {
        self.defined.get(name).copied().flatten()
    }

    fn same_copy(&self, par: &bald_par::Par, other: &Self, signature: &[u8]) -> bool {
        let (a, b) = (self.object, other.object);
        let (Some(here), Some(there)) = (self.groups.get(signature), other.groups.get(signature)) else { return false };
        let (here, there) = (loaded(a, here), loaded(b, there));
        here.len() == there.len()
            && here.iter().zip(&there).all(|(&i, &j)| {
                let (x, y) = (a.elf.sections[i], b.elf.sections[j]);
                let shape = |s: &bald_elf_replace_elf::Section| (s.kind, s.flags, s.size, s.align, s.entsize);
                if shape(&x) != shape(&y) || a.section_name(i) != b.section_name(j) {
                    return false;
                }
                if x.kind != SHT_NOBITS && a.elf.bytes(i) != b.elf.bytes(j) {
                    return false;
                }
                let (p, q) = (a.relocations_of(par, i), b.relocations_of(par, j));
                self.same_targets(par, (&here, i, &p, 0), other, (&there, j, &q, 0))
            })
            && self.same_frames(par, &here, other, &there)
    }

    /// Whether relocations at the same places, counted from the last number, lead to the same things. Each side has the
    /// sections of the group and the one with the relocations.
    fn same_targets(
        &self,
        par: &bald_par::Par,
        (here, i, p, from): (&[usize], usize, &[Rela], u64),
        other: &Self,
        (there, j, q, start): (&[usize], usize, &[Rela], u64),
    ) -> bool {
        p.len() == q.len()
            && p.iter().zip(q).all(|(p, q)| {
                (p.offset - from, p.kind) == (q.offset - start, q.kind)
                    && match (target(self.object, here, i, p), target(other.object, there, j, q)) {
                        (Some(Target::Constant(x, at)), Some(Target::Constant(y, there))) => {
                            self.text(par, (x, at)).is_some_and(|text| Some(text) == other.text(par, (y, there)))
                        }
                        (Some(Target::Table(x, at)), Some(Target::Table(y, there))) => {
                            self.same_tables(par, (x, at), other, (y, there))
                        }
                        (Some(p), Some(q)) => p == q,
                        _ => false,
                    }
            })
    }

    /// Whether the functions of the group have the same unwind records: ranges, instructions, exception tables, and all
    /// that their common information entries say, with the personality routine.
    fn same_frames(&self, par: &bald_par::Par, here: &[usize], other: &Self, there: &[usize]) -> bool {
        let (Some(mine), Some(theirs)) = (self.frames(par), other.frames(par)) else { return false };
        here.iter().zip(there).all(|(&i, &j)| {
            let (mut p, mut q) = (mine.of(i), theirs.of(j));
            loop {
                let ((of, x), (at, y)) = match (p.next(), q.next()) {
                    (None, None) => return true,
                    (Some(p), Some(q)) => (p, q),
                    _ => return false,
                };
                // The first eight bytes of a record are its length and the distance to its entry.
                let (a, b) = (self.entry(of, x.cie), other.entry(at, y.cie));
                let pairs = [((x.start + 8, x.end), (y.start + 8, y.end)), (a, b)];
                let same = pairs.into_iter().all(|((from, to), (start, end))| {
                    let (a, b) = (self.object.elf.bytes(of), other.object.elf.bytes(at));
                    let bytes = a.and_then(|a| a.get(from..to)).zip(b.and_then(|b| b.get(start..end)));
                    let (p, q) = (mine.within(of, from, to), theirs.within(at, start, end));
                    // (The empty instructions at the end of a record fill it up.)
                    bytes.is_some_and(|(a, b)| filled(a) == filled(b))
                        && self.same_targets(par, (here, of, &p, from as u64), other, (there, at, &q, start as u64))
                });
                if !same {
                    return false;
                }
            }
        })
    }

    /// Whether two exception tables are the same. A table tells its own end, so the zeros up to the next one do not matter.
    fn same_tables(
        &self,
        par: &bald_par::Par,
        (of, from): (usize, usize),
        other: &Self,
        (at, start): (usize, usize),
    ) -> bool {
        let (Some(mine), Some(theirs)) = (self.frames(par), other.frames(par)) else { return false };
        let ends = |frames: &Frames, object: &Object<'_>, (of, from)| {
            let next = frames.tables.get(frames.tables.partition_point(|&table| table <= (of, from)));
            let end = object.elf.bytes(of).map_or(0, <[u8]>::len);
            next.filter(|next| next.0 == of).map_or(end, |next| next.1)
        };
        let (to, end) = (ends(mine, self.object, (of, from)), ends(theirs, other.object, (at, start)));
        let a = self.object.elf.bytes(of).and_then(|bytes| bytes.get(from..to));
        let b = other.object.elf.bytes(at).and_then(|bytes| bytes.get(start..end));
        let (p, q) = (mine.within(of, from, to), theirs.within(at, start, end));
        a.zip(b).is_some_and(|(a, b)| filled(a) == filled(b))
            && self.same_targets(par, (&[], of, &p, from as u64), other, (&[], at, &q, start as u64))
    }

    /// Where the common information entry at `at` of a section is.
    fn entry(&self, section: usize, at: usize) -> (usize, usize) {
        let length = self.object.elf.bytes(section).and_then(|bytes| bytes.get(at..at + 4)).unwrap_or_default();
        let length = <[u8; 4]>::try_from(length).map_or(0, u32::from_le_bytes);
        (at, at.saturating_add(4).saturating_add(length as usize))
    }

    fn frames(&self, par: &bald_par::Par) -> Option<&Frames> {
        let read = || {
            let object = self.object;
            let mut frames = Frames { records: Vec::new(), relocations: Vec::new(), tables: Vec::new() };
            for section in (0..object.elf.sections.len()).filter(|&i| object.section_name(i) == b".eh_frame") {
                let mut relocations = object.relocations_of(par, section);
                relocations.sort_by_key(|rela| rela.offset);
                for fde in bald_elf_replace_eh::parse(object.elf.bytes(section)?).ok()?.into_fdes() {
                    let first = relocations.partition_point(|rela| rela.offset < fde.begin as u64);
                    let begin = relocations.get(first).filter(|rela| rela.offset == fde.begin as u64)?;
                    let function = object.symbols.get(begin.sym as usize)?;
                    frames.records.push((function.shndx as usize, section, fde));
                }
                frames.tables.extend(relocations.iter().filter_map(|rela| table(object, rela)));
                frames.relocations.extend(relocations.into_iter().map(|rela| (section, rela)));
            }
            frames.tables.sort_unstable();
            frames.tables.dedup();
            for of in frames.tables.chunk_by(|a, b| a.0 == b.0).map(|of| of[0].0) {
                frames.relocations.extend(object.relocations_of(par, of).into_iter().map(|rela| (of, rela)));
            }
            frames.relocations.sort_by_key(|(of, rela)| (*of, rela.offset));
            frames.records.sort_by_key(|(function, ..)| *function);
            Some(frames)
        };
        self.frames.get_or_init(read).as_ref()
    }

    /// The text at a place, with the zero byte that ends it. `None` if it is not surely one: another constant would have to
    /// be compared up to an end that the object does not tell.
    fn text(&self, par: &bald_par::Par, (of, at): (usize, usize)) -> Option<&[u8]> {
        let bytes = self.object.elf.bytes(of)?;
        let section = self.object.elf.sections[of];
        if section.flags & (SHF_MERGE | SHF_STRINGS) == SHF_MERGE | SHF_STRINGS && section.entsize == 1 {
            let rest = bytes.get(at..)?;
            return rest.get(..=rest.iter().position(|&byte| byte == 0)?);
        }
        let starts = self.starts.get_or_init(|| {
            let sections = 0..self.object.elf.sections.len();
            let mut starts: Vec<(usize, usize, bool)> = sections
                .filter(|&section| self.object.allocated(section))
                .flat_map(|section| {
                    let relocations = self.object.relocations_of(par, section);
                    relocations.into_iter().filter_map(move |rela| constant(self.object, section, &rela))
                })
                .collect();
            starts.sort_unstable();
            starts
        });
        let next = starts.partition_point(|&(section, start, _)| (section, start) <= (of, at));
        let (end, exact) = match starts.get(next) {
            Some(&(section, end, exact)) if section == of => (end, exact),
            _ => (bytes.len(), true),
        };
        // Code can refer to a place ahead of a named array, but not to a text there.
        let named = self.object.symbols.iter().filter(|symbol| symbol.shndx as usize == of && symbol.size != 0);
        let named = named.map(|symbol| symbol.value as usize).filter(|&start| start > at && start <= end).min();
        let constant = bytes.get(at..named.unwrap_or(end))?;
        let length = constant.iter().position(|&byte| byte == 0)?;
        let (text, rest) = constant.split_at(length);
        // The next constant can start some bytes further on, and these bytes be part of this one, if it is no text.
        let readable = !text.is_empty() && text.iter().all(|&byte| byte >= b' ' || matches!(byte, b'\t' | b'\n'));
        if rest.iter().any(|&byte| byte != 0) || !exact && !readable {
            return None;
        }
        let end = at + length + 1;
        let relocated = |rela: &Rela| rela.offset < end as u64 && rela.offset.saturating_add(8) > at as u64;
        let plain = !self.object.relocations_of(par, of).iter().any(relocated);
        constant.get(..=length).filter(|_| plain)
    }
}

/// A record or table without the empty instructions or zeros at its end.
fn filled(record: &[u8]) -> &[u8] {
    record.iter().rposition(|&byte| byte != 0).map_or(&[], |last| &record[..=last])
}

impl Frames {
    /// The records of a section's functions, in the order of the object, each with the section that it is in.
    fn of(&self, function: usize) -> impl Iterator<Item = (usize, &Fde)> {
        let first = self.records.partition_point(|&(of, ..)| of < function);
        let records = self.records[first..].iter().take_while(move |&&(of, ..)| of == function);
        records.map(|(_, section, fde)| (*section, fde))
    }
    fn within(&self, section: usize, from: usize, to: usize) -> Vec<Rela> {
        let first = self.relocations.partition_point(|(of, rela)| (*of, rela.offset) < (section, from as u64));
        let inside =
            self.relocations[first..].iter().take_while(|(of, rela)| *of == section && rela.offset < to as u64);
        inside.map(|&(_, rela)| rela).collect()
    }
}

/// Whether the definitions that `a` and `b` have of the global `name` are in copies of one group.
pub fn grouped(a: &Copies<'_, '_>, b: &Copies<'_, '_>, name: &[u8]) -> bool {
    a.signature(name).is_some_and(|here| Some(here) == b.signature(name))
}

/// The members of `group` that a link places in memory.
fn loaded(object: &Object<'_>, group: &Group<'_>) -> Vec<usize> {
    let loaded = |&i: &usize| object.elf.sections.get(i).is_some_and(|section| section.flags & SHF_ALLOC != 0);
    group.members.iter().copied().filter(loaded).collect()
}
