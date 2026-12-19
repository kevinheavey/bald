// Drive the production import and version-requirement code directly and
// compare its tables with what the linkers wrote.
use bald_elf_replace_elf::{string, u16_at, u32_at};
use bald_elf_replace_image::Image;
use bald_elf_replace_dynsym::imports::{Library, NewImport, Requirements, Version, elf_hash, entries};

fn section<'a>(image: &Image<'a>, name: &[u8]) -> &'a [u8] {
    image.elf.bytes(image.elf.find(name).unwrap()).unwrap()
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    if args[1] == "--bare" {
        return bare_cases();
    }
    let before = std::fs::read(&args[1]).unwrap();
    let after = std::fs::read(&args[2]).unwrap();
    // Both snapshots are shared libraries linked by dyn_incremental.py.
    let tls = bald_elf_replace_elf::TlsCalls::Keep;
    let a = Image::parse(&before, tls).unwrap();
    let b = Image::parse(&after, tls).unwrap();
    let mut req = Requirements::read(&a).unwrap();
    let mut names = section(&a, b".dynstr").to_vec();
    let mut new = Vec::new();
    let mut indices = Vec::new();
    let mut strong = rustc_hash::FxHashSet::default();
    for demand in &args[3..] {
        let (name, version) = demand.split_once(':').unwrap();
        let weak = name.starts_with('?');
        let name = name.trim_start_matches('?').as_bytes();
        let mut old = None;
        for (i, row) in section(&a, b".dynsym").chunks_exact(24).enumerate() {
            if string(&names, u32_at(row, 0).unwrap()).unwrap() == name {
                old = u16_at(section(&a, b".gnu.version"), 2 * i);
            }
        }
        let index = match old {
            Some(i) => i,
            None => {
                let import = NewImport {
                    name: name.into(),
                    version: Some(version.as_bytes().into()),
                    weak,
                    kind: 1,
                    libraries: vec![b"lib.so".to_vec()],
                };
                entries(&a, &names, &[import], &mut req, &mut new).unwrap()[0].1
            }
        };
        if !weak {
            strong.insert(index);
        }
        indices.push(index);
    }
    let mut had: rustc_hash::FxHashSet<u16> =
        section(&a, b".gnu.version").chunks_exact(2).map(|v| u16_at(v, 0).unwrap() & 0x7fff).collect();
    had.extend(indices.iter().copied());
    req.had(&had);
    req.keep(&indices.into_iter().collect());
    req.weaken(&strong);
    names.extend(new);
    assert_eq!(names, section(&b, b".dynstr"));
    let (data, count) = req.encode();
    assert_eq!(data, section(&b, b".gnu.version_r"));
    assert_eq!(u64::from(count), b.dynamic.as_ref().unwrap().get(0x6fff_ffff).unwrap().1);
}

// Three sparse requirements in two libraries, with a high-bit index and
// two copies of one spelling. Each can be bare, retired, weak or strong.
// Emit the physical Vernaux index and flags, and whether a write is due.
fn bare_cases() {
    for code in 0u16..512 {
        let mut req = Requirements::default();
        let mut had = rustc_hash::FxHashSet::default();
        let mut used = rustc_hash::FxHashSet::default();
        let mut strong = rustc_hash::FxHashSet::default();
        for (j, index) in [2u16, 0x8005, 9].into_iter().enumerate() {
            let id = index & 0x7fff;
            let state = (code >> (2 * j)) & 3;
            if state != 0 {
                had.insert(id);
            }
            if state >= 2 {
                used.insert(id);
            }
            if state == 3 {
                strong.insert(id);
            }
            if j != 1 {
                let name = if j == 0 { 1 } else { 3 };
                req.libraries.push(Library { name, text: vec![name as u8], versions: Vec::new() });
            }
            let text = if j == 1 { b"Y" } else { b"X" };
            req.libraries.last_mut().unwrap().versions.push(Version {
                index,
                flags: if code & (1 << (6 + j)) == 0 { 2 } else { 0 },
                name: if j == 1 { 7 } else { 5 },
                hash: elf_hash(text),
                text: text.to_vec(),
            });
        }
        req.had(&had);
        req.keep(&used);
        req.weaken(&strong);
        let (bytes, count) = req.encode();
        print!("{code} {count} {}", u8::from(req.changed));
        let mut p = 0;
        for _ in 0..count {
            let n = u16_at(&bytes, p + 2).unwrap();
            let library = u32_at(&bytes, p + 4).unwrap();
            p += 16;
            for _ in 0..n {
                print!(" {library}/{}/{}", u16_at(&bytes, p + 6).unwrap(), u16_at(&bytes, p + 4).unwrap());
                p += 16;
            }
        }
        assert_eq!(p, bytes.len());
        println!();
    }
}
