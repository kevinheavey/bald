// LENGTHS is sampled from an ELF symbol table. Only the locations of NULs
// affect the scan. Generate one contiguous table outside the timed loop.
#[inline(never)]
pub fn measure(names: &[u8], rounds: usize) -> usize {
    let mut count = 0usize;
    let mut round = 0usize;
    while round < rounds {
        let mut start = 0usize;
        while start < names.len() {
            let name = c_str(names, start as u32);
            start += name.len() + 1;
            count += 1;
        }
        round += 1;
    }
    count
}

pub fn exercise() {
    let mut names = Vec::<u8>::new();
    for &len in LENGTHS {
        names.resize(names.len() + len as usize, b'a');
        names.push(0);
    }
    assert_eq!(c_str(&names, 0).len(), LENGTHS[0] as usize);
    assert_eq!(measure(&names, ROUNDS), ROUNDS * LENGTHS.len());
}
