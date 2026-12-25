//! Code that runs on, told for all sections of an object at once and one by one.
use bald_elf64_view::runs_on::any;

const X86_64: u16 = 62;
const AARCH64: u16 = 183;

/// (value, size, kind, name in `NAMES`, section)
type Symbol = (u64, u64, u8, u32, u16);

/// `$x`, `$d` and another name.
const NAMES: &[u8] = b"\0$x\0$d\0f\0";

/// An object with `codes`, a section each from 1 on.
fn object(machine: u16, codes: &[&[u8]], symbols: &[Symbol]) -> Vec<u8> {
    let mut out = vec![0; 64];
    let mut headers = vec![[0u8; 64]];
    let mut add = |kind: u32, flags: u64, data: &[u8], link: u32| {
        let mut header = [0; 64];
        header[4..8].copy_from_slice(&kind.to_le_bytes());
        header[8..16].copy_from_slice(&flags.to_le_bytes());
        header[24..32].copy_from_slice(&(out.len() as u64).to_le_bytes());
        header[32..40].copy_from_slice(&(data.len() as u64).to_le_bytes());
        header[40..44].copy_from_slice(&link.to_le_bytes());
        out.extend(data);
        headers.push(header);
    };
    codes.iter().for_each(|code| add(1, 6, code, 0));
    let mut table = Vec::new();
    for &(value, size, kind, name, section) in symbols {
        table.extend(name.to_le_bytes());
        table.extend([0x10 | kind, 0]);
        table.extend(section.to_le_bytes());
        table.extend(value.to_le_bytes());
        table.extend(size.to_le_bytes());
    }
    let strings = codes.len() as u32 + 2;
    add(2, 0, &table, strings);
    add(3, 0, NAMES, 0);
    let (at, count) = (out.len() as u64, headers.len() as u16);
    out.extend(headers.iter().flatten());
    out[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    out[16..18].copy_from_slice(&1u16.to_le_bytes());
    out[18..20].copy_from_slice(&machine.to_le_bytes());
    out[20..24].copy_from_slice(&1u32.to_le_bytes());
    out[40..48].copy_from_slice(&at.to_le_bytes());
    out[52..54].copy_from_slice(&64u16.to_le_bytes());
    out[58..60].copy_from_slice(&64u16.to_le_bytes());
    out[60..62].copy_from_slice(&count.to_le_bytes());
    out[62..64].copy_from_slice(&(count - 1).to_le_bytes());
    out
}

#[test]
fn all_sections_together_give_what_each_gives_alone() {
    // `bl`, `ret`, `mov w0, #40`.
    let codes: [[u8; 4]; 3] = [0x9400_0000u32, 0xd65f_03c0, 0x5280_0500].map(u32::to_le_bytes);
    let mut seed = 1u64;
    let mut random = |limit: u64| {
        seed = seed.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f);
        (seed >> 33) % limit
    };
    let mut counts = [0; 2];
    for _ in 0..4000 {
        let sections: Vec<&[u8]> = (0..1 + random(4)).map(|_| &codes[random(3) as usize][..]).collect();
        let symbols: Vec<Symbol> = (0..random(14))
            .map(|_| {
                let size = if random(40) == 0 { u64::MAX } else { random(6) };
                let (kind, name) = [(2, 7), (0, 1), (0, 4), (0, 7), (10, 7)][random(5) as usize];
                (random(5), size, kind, name, random(sections.len() as u64 + 2) as u16)
            })
            .collect();
        // Each section alone, with the symbols in it.
        let alone = (1..).zip(&sections).any(|(index, code)| {
            let own = symbols.iter().filter(|symbol| symbol.4 == index);
            any(&object(AARCH64, &[code], &own.map(|&(v, s, k, n, _)| (v, s, k, n, 1)).collect::<Vec<_>>()))
        });
        assert_eq!(any(&object(AARCH64, &sections, &symbols)), alone, "{sections:x?} {symbols:?}");
        counts[usize::from(alone)] += 1;
    }
    assert!(counts.iter().all(|&count| count > 500), "{counts:?}");
}

/// A walk over the symbols for each section takes minutes.
#[test]
fn many_functions_that_end_in_a_call_do_not_run_on() {
    const CALL: &[u8] = &[0xe8, 0, 0, 0, 0];
    let mut symbols: Vec<Symbol> = vec![(0, 0, 0, 7, 0); 1_000_000];
    symbols.extend((1..=60_000).map(|section| (0, 5, 2, 7, section)));
    let codes = vec![CALL; 60_000];
    assert!(!any(&object(X86_64, &codes, &symbols)));
    symbols.pop();
    assert!(any(&object(X86_64, &codes, &symbols)));
}
