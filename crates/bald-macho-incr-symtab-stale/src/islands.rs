//! Names for the jumps a patch leaves where functions were, so that a
//! debugger steps through them.
//!
//! LLDB (21 on) steps on through code whose symbol's name ends in `.island`,
//! as a linker's branch islands' do, and else steps over a call that lands
//! on a jump, which has no lines. The jump keeps its function's own symbol,
//! and `dladdr` answers with the first global at an address, so the second
//! name is a debugging entry, which only debuggers read: an `N_GSYM`, since
//! LLDB prefers an external symbol, and that is the only one of those
//! entries it takes for one. They come before the first object's group:
//! dsymutil looks up the names inside a group in its object, and warns.
use crate::table::{Part, Symbols};
use bald_macho_incr_image::image::OutputImage;
use bald_macho_types::{N_GSYM, Nlist64};
use rustc_hash::FxHashSet;
use std::borrow::Cow;

const SUFFIX: &[u8] = b".island";

/// The entries for `thunks`, each a function's name and where its jump is.
pub fn entries<'n>(
    thunks: impl Iterator<Item = (&'n [u8], u64)>,
    image: &OutputImage,
    intern: &mut impl FnMut(Vec<u8>) -> u32,
) -> Result<Vec<Nlist64>, String> {
    thunks
        .map(|(function, at)| {
            let n_sect = section_at(image, at).ok_or("a jump lies in no section")?;
            Ok(Nlist64 { n_strx: intern([function, SUFFIX].concat()), n_type: N_GSYM, n_sect, n_desc: 0, n_value: at })
        })
        .collect()
}

/// The number of the section holding `at`.
pub fn section_at(image: &OutputImage, at: u64) -> Option<u8> {
    let mut sections = image.sections.iter();
    sections.find(|section| section.addr <= at && at - section.addr < section.size).map(|section| section.number)
}

/// Keep the old table's jumps in `locals`, but those of the functions
/// `gone`, whose names go to `dropped`; and how many entries they were.
pub fn keep<'n>(
    symbols: Symbols<'_>,
    nlocal: usize,
    locals: &mut Part,
    gone: &FxHashSet<&[u8]>,
    name: impl Fn(u32) -> Option<Cow<'n, [u8]>>,
    mut dropped: impl FnMut(Cow<'n, [u8]>, u32),
) -> Result<usize, String> {
    let mut index = 0;
    while index < nlocal {
        let symbol = symbols.at(index);
        if symbol.n_type != N_GSYM {
            break;
        }
        let name = name(symbol.n_strx).ok_or("a jump's name cannot be read")?;
        if name.strip_suffix(SUFFIX).is_some_and(|function| gone.contains(function)) {
            dropped(name, symbol.n_strx);
        } else {
            locals.keep(index..index + 1);
        }
        index += 1;
    }
    Ok(index)
}
