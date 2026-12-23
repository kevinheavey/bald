//! Keep independent descriptions of a wrong link in agreement. Restrict
//! each plan to the specific x86-64 layouts we can recognize.
use super::{Dead, Edit, Image, long, rotated, word};
use iced_x86::{Decoder, DecoderOptions, Mnemonic, Register};
use object::{LittleEndian as Le, Object, ObjectSection, ObjectSymbol, SymbolKind, elf};

// Leave the entry point intact. Exchange main's symbol extent with another
// function and make the startup instruction pass that function to libc.
pub(super) fn startup(file: &Image<'_>, seed: usize) -> Option<Vec<Edit>> {
    let text = file.section_by_name(".text")?;
    let table = file.section_by_name(".symtab")?;
    let functions: Vec<_> = file
        .symbols()
        .filter(|s| s.kind() == SymbolKind::Text && s.section_index() == Some(text.index()) && s.size() > 0)
        .collect();
    let start = functions.iter().find(|s| s.address() == file.entry() && s.name().ok() == Some("_start"))?;
    let main = functions.iter().find(|s| s.name().ok() == Some("main"))?;
    let (_, other) =
        rotated(&functions, seed).find(|(_, s)| s.address() != main.address() && s.address() != file.entry())?;
    let data = text.data_range(start.address(), start.size()).ok()??;
    let mut decoder = Decoder::with_ip(64, data, start.address(), DecoderOptions::NONE);
    while decoder.can_decode() {
        let ins = decoder.decode();
        if ins.mnemonic() == Mnemonic::Lea
            && ins.op0_register() == Register::RDI
            && ins.memory_base() == Register::RIP
            && ins.ip_rel_memory_address() == main.address()
        {
            let displacement = i32::try_from(i128::from(other.address()) - i128::from(ins.next_ip())).ok()?;
            let site = (text.file_range()?.0 + (ins.ip() - text.address())) as usize
                + decoder.get_constant_offsets(&ins).displacement_offset();
            let base = table.file_range()?.0 as usize;
            let (a, b) = (main.index().0 * 24 + 8, other.index().0 * 24 + 8);
            let rows = table.data().ok()?;
            return Some(vec![
                Edit::new(site, displacement.to_le_bytes()),
                Edit::new(base + a, &rows[b..b + 16]),
                Edit::new(base + b, &rows[a..a + 16]),
            ]);
        }
    }
    None
}

// Shift the start of an FDE by one byte while preserving its end, and
// update its search key. Neither sortedness nor index/FDE agreement breaks.
pub(super) fn frame(file: &Image<'_>, dead: &Dead, seed: usize) -> Option<Vec<Edit>> {
    let hdr = file.section_by_name(".eh_frame_hdr")?;
    let frames = file.section_by_name(".eh_frame")?;
    let text = file.section_by_name(".text")?;
    let bytes = hdr.data().ok()?;
    if bytes.get(..4)? != [1, 0x1b, 3, 0x3b] {
        return None;
    }
    let rows = bytes.get(12..)?.as_chunks::<8>().0;
    if rows.len() != word(&bytes[8..]) as usize {
        return None;
    }
    let relative = |v: &[u8]| hdr.address().checked_add_signed(i64::from(word(v) as i32));
    for (i, row) in rotated(rows, seed) {
        let pc = relative(row)?;
        let fde = relative(&row[4..])?;
        let Some(data) = frames.data_range(fde, 16).ok()? else { continue };
        let delta = word(&data[8..]) as i32;
        let size = word(&data[12..]);
        if word(data) < 12
            || word(&data[4..]) == 0
            || size <= 1
            || dead.covers(pc)
            || (fde + 8).checked_add_signed(i64::from(delta)) != Some(pc)
            || text.data_range(pc, u64::from(size)).ok()?.is_none()
            || rows.get(i + 1).is_some_and(|next| relative(next).is_none_or(|limit| limit <= pc + 1))
        {
            continue;
        }
        let site = (frames.file_range()?.0 + (fde - frames.address())) as usize;
        let index = hdr.file_range()?.0 as usize + 12 + i * 8;
        return Some(vec![
            Edit::new(index, (word(row) as i32).checked_add(1)?.to_le_bytes()),
            Edit::new(site + 8, delta.checked_add(1)?.to_le_bytes()),
            Edit::new(site + 12, (size - 1).to_le_bytes()),
        ]);
    }
    None
}

// Exchange the identities of two imported functions. Keep each name
// paired with its original version and leave the relocation indices alone.
pub(super) fn versions(file: &Image<'_>, dead: &Dead, seed: usize) -> Option<Vec<Edit>> {
    let symbols = file.section_by_name(".dynsym")?;
    let versions = file.section_by_name(".gnu.version")?;
    let rows = symbols.data().ok()?.as_chunks::<24>().0;
    let keys = versions.data().ok()?.as_chunks::<2>().0;
    if keys.len() != rows.len() {
        return None;
    }
    // The symbols of the imports that the program uses.
    let used: Vec<_> = [".rela.plt", ".rela.dyn"]
        .into_iter()
        .filter_map(|name| file.section_by_name(name)?.data().ok())
        .flat_map(|data| data.as_chunks::<24>().0)
        .filter(|r| dead.uses(long(&r[..])))
        .map(|r| word(&r[12..]) as usize)
        .collect();
    let mut imports = rotated(rows, seed).filter(|(i, s)| {
        used.contains(i)
            && s[4] == (elf::STB_GLOBAL << 4 | elf::STT_FUNC)
            && s[5..] == [0; 19]
            && (2..0x8000).contains(&u16::from_le_bytes(keys[*i]))
    });
    let (i, a) = imports.next()?;
    let (j, b) = imports.find(|(j, b)| keys[*j] != keys[i] && a[..4] != b[..4])?;
    let names = symbols.file_range()?.0 as usize;
    let vers = versions.file_range()?.0 as usize;
    Some(vec![
        Edit::new(names + i * 24, &b[..4]),
        Edit::new(names + j * 24, &a[..4]),
        Edit::new(vers + i * 2, keys[j]),
        Edit::new(vers + j * 2, keys[i]),
    ])
}

// Each stub still jumps through a valid slot, which initially points
// back to that stub's push of the correct resolver index for the slot.
// The mapping from caller-visible stub addresses to imports is wrong.
pub(super) fn lazy(file: &Image<'_>, dead: &Dead, seed: usize) -> Option<Vec<Edit>> {
    let plt = file.section_by_name(".plt")?;
    let got = file.section_by_name(".got.plt")?;
    let rela = file.section_by_name(".rela.plt")?;
    let rows = rela.data().ok()?.as_chunks::<24>().0;
    let mut stubs = rotated(rows, seed).filter_map(|(i, r)| {
        if word(&r[8..]) != elf::R_X86_64_JUMP_SLOT {
            return None;
        }
        let slot = long(r);
        if !dead.uses(slot) {
            return None;
        }
        let push = long(got.data_range(slot, 8).ok()??);
        let code = plt.data_range(push.checked_sub(6)?, 16).ok()??;
        if code[..2] != [0xff, 0x25]
            || code[6] != 0x68
            || code[11] != 0xe9
            || word(&code[7..]) as usize != i
            || push.checked_add_signed(i64::from(word(&code[2..]) as i32)) != Some(slot)
        {
            return None;
        }
        Some((i as u32, word(&r[12..]), slot, push))
    });
    let a = stubs.next()?;
    let b = stubs.find(|s| s.1 != a.1)?;
    let mut edits = Vec::new();
    for ((_, _, _, push), (index, _, slot, _)) in [(a, b), (b, a)] {
        let pos = (plt.file_range()?.0 + (push - plt.address())) as usize;
        let offset = (got.file_range()?.0 + (slot - got.address())) as usize;
        let displacement = i32::try_from(i128::from(slot) - i128::from(push)).ok()?;
        edits.push(Edit::new(pos - 4, displacement.to_le_bytes()));
        edits.push(Edit::new(pos + 1, index.to_le_bytes()));
        edits.push(Edit::new(offset, push.to_le_bytes()));
    }
    Some(edits)
}

// Reverse the roles of equally sized initializer and finalizer arrays.
// Keep the section names, types, and loader-facing pointers in agreement.
// The original slot contents and relocation records remain intact.
pub(super) fn hooks(file: &Image<'_>) -> Option<Vec<Edit>> {
    let init = file.section_by_name(".init_array")?;
    let fini = file.section_by_name(".fini_array")?;
    if init.size() == 0 || init.size() != fini.size() {
        return None;
    }
    let dynamic = file.section_by_name(".dynamic")?;
    let rows = dynamic.data().ok()?.as_chunks::<16>().0;
    let headers = file.elf_header().e_shoff.get(Le) as usize;
    let mut edits = Vec::new();
    for (from, to, tag) in [(&init, &fini, elf::DT_INIT_ARRAY), (&fini, &init, elf::DT_FINI_ARRAY)] {
        let i = rows.iter().position(|r| long(r) == u64::from(tag) && long(&r[8..]) == from.address())?;
        let header = to.elf_section_header();
        let offset = headers + from.index().0 * 64;
        edits.push(Edit::new(offset, header.sh_name.get(Le).to_le_bytes()));
        edits.push(Edit::new(offset + 4, header.sh_type.get(Le).to_le_bytes()));
        edits.push(Edit::new(dynamic.file_range()?.0 as usize + i * 16 + 8, to.address().to_le_bytes()));
    }
    Some(edits)
}
