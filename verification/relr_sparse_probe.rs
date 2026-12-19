use bald_elf_replace_elf::{Rela, Writes};
use bald_elf_replace_image::Image;
use bald_elf_replace_spans::cursor::Area;
use bald_elf_replace_state::State;
use bald_elf_types::{DT_RELA, DT_RELASZ};
use bald_par::Par;
use rayon::prelude::*;

// relr_native.py writes the production module, possibly mutated, next to
// this driver, and appends the ELF fixture.
mod in_place;
use in_place::in_place;

fn run(par: &Par, split: usize, count: usize, same: bool, room: u64, new: &[u64]) {
    let (bytes, mut state) = fixture::empty(62);
    let mut file = bytes.to_vec();
    let used = (count * 24) as u64;
    file.resize(640.max(384 + used as usize), 0);
    file[216..224].copy_from_slice(&used.to_le_bytes());
    file[248..256].copy_from_slice(&(split as u64).to_le_bytes());
    let row = |offset: u64, relative: bool| Rela {
        offset,
        sym: if relative { 0 } else { 3 },
        kind: if relative { 8 } else { 6 },
        addend: -(offset as i64) - 1,
    };
    for (i, bytes) in file[384..384 + used as usize].chunks_exact_mut(24).enumerate() {
        let at = if i < split { i } else { i - split + 10 };
        bytes.copy_from_slice(&row(at as u64, i < split).encode());
    }
    let addr = (1 << 32) + 384 + u64::from(!same);
    state.rela_dyn = Area::new(addr, 384, used, room).unwrap();
    let image = Image::parse(&file, bald_elf_replace_elf::TlsCalls::Relax).unwrap();
    let mut writes = Writes::default();
    let coming: Vec<_> = new.iter().map(|&x| row(x, x < 10)).collect();
    let result = in_place(par, &image, &state, &|x| matches!(x, 1 | 2 | 4 | 10), &coming, &mut writes);
    if count > 1000 {
        println!("{}", result.is_some());
        return;
    }
    if let Some((area, n)) = result {
        print!("{} {n}", area.used());
    } else {
        print!("-");
    }
    for (at, bytes) in writes.bytes {
        print!(" {at} {bytes:?}");
    }
    println!();
}

fn main() {
    Par::enter(|par| {
        run(par, 6, 6, true, 512, &[6]);
        run(par, 6, 8, true, 512, &[6, 7, 8, 9]);
        run(par, 6, 8, true, 512, &[6, 11]);
        run(par, 6, 8, true, 192, &[6, 7, 8, 9, 11]);
        run(par, 6, 8, true, 512, &[]);
        run(par, 6, 8, false, 512, &[6]);
        run(par, 7, 6, true, 512, &[6]);
        run(par, 6, 4102, true, 100000, &[]);
        run(par, 6, 4103, true, 100000, &[]);
    });
}
