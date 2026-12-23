use anyhow::Result;
use bald_binary_read::endian::Endian;
use bald_error::implementation::integer_context as int_context;
use bald_macho_core::Arch;
use bald_macho_types::{N_SECT, Nlist64, RelocationInfo};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::{OutSect, is_subtractor};
use bald_macho_rel_strtab::Strtab;

const EXTERN: u32 = 1 << 27;

/// A symbol by its index in the table as built, or among the new locals.
#[derive(Clone, Copy)]
enum Sym {
    Old(usize),
    New(usize),
}

// Only the two length bits of a relocation can supply a width. Keep
// that width for the deferred write, distinct from the field offset.
mod pair {
    use bald_macho_core::{read_field, write_field};
    use bald_macho_types::{FieldWidth, RelocationInfo};

    #[repr(transparent)]
    pub(super) struct Width(FieldWidth);

    impl Width {
        pub(super) fn of(sub: &RelocationInfo) -> Self {
            Self(sub.width())
        }

        pub(super) fn distance(&self, bytes: &[u8], offset: usize) -> i64 {
            let raw = read_field(bytes, offset, self.0);
            if self.0 == FieldWidth::EIGHT { raw as i64 } else { i64::from(raw as u32 as i32) }
        }

        pub(super) fn write(self, bytes: &mut [u8], offset: usize, addend: i64) {
            write_field(bytes, offset, self.0, addend as u64);
        }
    }
}

/// Where atoms start: output section and address.
pub type AtomStarts = FxHashSet<(u32, u64)>;

/// Make each section-based `SUBTRACTOR`/`UNSIGNED` pair in the output
/// `__eh_frame` (an FDE's `pc_begin` or LSDA pointer) an extern pair, as
/// ld64 -r writes them and as lld requires: the subtrahend a local symbol
/// at the FDE's start, the minuend a symbol at the target, the field the
/// field's (negated) offset in the FDE. Symbols the pairs need and the
/// table lacks are added as locals, ahead of the externals, whose indices
/// move up accordingly.
///
/// An added label where no atom starts, as `atom_starts` lists them, is an
/// alternate entry: a function may have several FDEs, and a plain symbol at
/// the second would cut it in two.
pub fn extern_eh_frame_pairs(
    arch: Arch,
    atom_starts: &dyn Fn(&[OutSect]) -> AtomStarts,
    out: &mut [OutSect],
    out_number: &[u32],
    syms: &mut Vec<Nlist64>,
    strtab: &mut Strtab,
) -> Result<()> {
    let Some(eh) = out.iter().position(OutSect::is_eh_frame) else {
        return Ok(());
    };
    let section_based_pair = |relocs: &[RelocationInfo], i: usize| {
        let (sub, minuend) = (&relocs[i], &relocs[i + 1]);
        is_subtractor(arch, sub.r_type())
            && !sub.is_extern()
            && minuend.r_type() == 0
            && !minuend.is_extern()
            && minuend.r_address == sub.r_address
    };
    let relocs = &out[eh].relocs;
    let pairs: Vec<usize> = (0..relocs.len().saturating_sub(1)).filter(|&i| section_based_pair(relocs, i)).collect();
    if pairs.is_empty() {
        return Ok(());
    }
    let starts: Vec<usize> = bald_eh_frame_read::records(&out[eh].bytes, Endian::Little)
        .filter_map(|entry| match entry {
            Ok(bald_eh_frame_read::Entry::Record(record)) => Some(record.offset()),
            _ => None,
        })
        .collect();
    let first_global = syms.iter().position(Nlist64::is_ext).unwrap_or(syms.len());
    // A symbol's final index: an existing one's moves up past the new
    // locals when it is external.
    let mut at: FxHashMap<(u8, u64), Sym> = FxHashMap::default();
    for (index, sym) in syms.iter().enumerate().rev() {
        if !sym.is_stab() && sym.n_type_field() == N_SECT {
            // A strong symbol outlasts weak ones at its address, whose copy
            // a later link may take from elsewhere.
            let entry = at.entry((sym.n_sect, sym.n_value));
            if sym.is_weak_def() {
                entry.or_insert(Sym::Old(index));
            } else {
                entry.insert_entry(Sym::Old(index));
            }
        }
    }
    // New locals, numbered from `first_global`, and each pair's rewrite.
    let mut locals: Vec<Nlist64> = Vec::new();
    let mut starting = None;
    let sections = &*out;
    let mut local = |sect: u8, value: u64, at: &mut FxHashMap<(u8, u64), Sym>| -> Result<Sym> {
        if let Some(&index) = at.get(&(sect, value)) {
            return Ok(index);
        }
        let index = Sym::New(first_global + locals.len());
        let starts_atom = u32::from(sect) == out_number[eh]
            || starting.get_or_insert_with(|| atom_starts(sections)).contains(&(u32::from(sect), value));
        locals.push(Nlist64 {
            n_strx: strtab.intern(format!("ltmp.eh.{sect}.{value:x}").as_bytes())?,
            n_type: N_SECT,
            n_sect: sect,
            n_desc: if starts_atom { 0 } else { bald_macho_types::N_ALT_ENTRY },
            n_value: value,
        });
        at.insert((sect, value), index);
        Ok(index)
    };
    let eh_sect = u8::try_from(out_number[eh]).map_err(|e| int_context(e, "-r output has over 255 sections"))?;
    let eh_addr = out[eh].addr;
    let mut rewrites = Vec::with_capacity(pairs.len());
    for &i in &pairs {
        let sub = out[eh].relocs[i];
        let minuend = out[eh].relocs[i + 1];
        let field = usize::try_from(sub.r_address).map_err(|e| int_context(e, "negative relocation address"))?;
        let Some(&fde) = starts.get(starts.partition_point(|&start| start <= field).wrapping_sub(1)) else {
            continue;
        };
        let width = pair::Width::of(&sub);
        let distance = width.distance(&out[eh].bytes, field);
        let target = (eh_addr + field as u64).wrapping_add_signed(distance);
        let target_sect = u8::try_from(minuend.symbolnum()).map_err(|e| int_context(e, "section number"))?;
        let pc = local(eh_sect, eh_addr + fde as u64, &mut at)?;
        let to = local(target_sect, target, &mut at)?;
        rewrites.push((i, pc, to, field, width, -((field - fde) as i64)));
    }
    // Extern relocations index symbols in 24 bits; the new locals push
    // every external up, so the last one must still fit.
    if syms.len() + locals.len() > 0x0100_0000 {
        anyhow::bail!("-r output has more than 2^24 symbols");
    }
    let shift = |sym: Sym| match sym {
        Sym::Old(index) if index >= first_global => (index + locals.len()) as u32,
        Sym::Old(index) | Sym::New(index) => index as u32,
    };
    // Externals move up past the new locals; so do references to them.
    if !locals.is_empty() {
        for section in out.iter_mut() {
            for reloc in &mut section.relocs {
                if reloc.is_extern() && reloc.symbolnum() as usize >= first_global {
                    let moved = reloc.symbolnum() + locals.len() as u32;
                    reloc.r_info = (reloc.r_info & 0xff00_0000) | moved;
                }
            }
        }
    }
    let section = &mut out[eh];
    for (i, pc, to, field, width, addend) in rewrites {
        width.write(&mut section.bytes, field, addend);
        let keep = |r: &RelocationInfo| r.r_info & 0xf700_0000;
        section.relocs[i].r_info = keep(&section.relocs[i]) | EXTERN | shift(pc);
        section.relocs[i + 1].r_info = keep(&section.relocs[i + 1]) | EXTERN | shift(to);
    }
    let globals = syms.split_off(first_global);
    syms.append(&mut locals);
    syms.extend(globals);
    Ok(())
}

#[test]
fn pair_rewrites_keep_the_subtractors_width() {
    for length in 0..4 {
        let width = pair::Width::of(&RelocationInfo { r_address: 1, r_info: length << 25 });
        let mut bytes = [0xff; 10];
        assert_eq!(width.distance(&bytes, 1), [255, 65535, -1, -1][length as usize]);
        bytes.fill(0x55);
        width.write(&mut bytes, 1, -8);
        let mut expected = [0x55; 10];
        let n = 1usize << length;
        expected[1..1 + n].copy_from_slice(&(-8i64).to_le_bytes()[..n]);
        assert_eq!(bytes, expected);
    }
}
