// Appended to imports.rs so the same executable exercises private methods
// for the original source and for each independently compiled mutation.
fn read_requirements(present: bool) -> Requirements {
    let mut elf = vec![0u8; 384];
    elf[..6].copy_from_slice(b"\x7fELF\x02\x01");
    elf[16] = 3;
    elf[18] = 62;
    if present {
        elf[40] = 64;
        elf[58] = 64;
        elf[60] = 4;
        elf[62] = 1;
        let names = b"\0.gnu.version_r\0";
        let strings = b"\0lib\0ver\0";
        for (i, offset, len) in [(1, 320u64, names.len()), (2, 336, strings.len()), (3, 352, 32)] {
            let p = 64 + i * 64;
            elf[p + 4] = 3;
            elf[p + 24..p + 32].copy_from_slice(&offset.to_le_bytes());
            elf[p + 32..p + 40].copy_from_slice(&(len as u64).to_le_bytes());
        }
        elf[256] = 1;
        elf[260..264].copy_from_slice(&0x6ffffffeu32.to_le_bytes());
        elf[296] = 2;
        elf[320..336].copy_from_slice(names);
        elf[336..345].copy_from_slice(strings);
        elf[352..384].copy_from_slice(&[
            1, 0, 1, 0, 1, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0x44, 0x33, 0x22, 0x11, 0x84, 0, 5, 128, 5, 0, 0, 0, 0, 0,
            0, 0,
        ]);
    }
    let image = Image::parse(&elf, bald_elf_replace_elf::TlsCalls::Keep).unwrap();
    Requirements::read(&image).unwrap()
}

fn main() {
    let (existing, other) = ([(b"lib".as_slice(), 1)], [(b"other".as_slice(), 19)]);
    let mut req = read_requirements(true);
    let mut appended = Vec::new();
    print!("{} {}", read_requirements(false).next, req.next);
    for (provider, name) in [(&existing, b"ver".as_slice()), (&existing, b"B"), (&other, b"C")] {
        let v = req.require(32, provider, name, &mut appended).map_or(-1, i32::from);
        print!(" {v} {}", req.next);
    }

    let had = [5, 6].into_iter().collect();
    req.had(&had);
    req.keep(&had);
    req.weaken(&[6].into_iter().collect());
    let (bytes, n) = req.encode();
    print!(" {n}");
    for byte in bytes {
        print!(" {byte}");
    }
    let mut req = read_requirements(true);
    req.libraries[0].versions[0].flags = 3;
    req.weaken(&[5].into_iter().collect());
    print!(" {}", req.libraries[0].versions[0].flags);
    req.next = 32767;
    print!(" {}", req.require(32, &existing, b"Z", &mut appended).is_none() as u8);

    // Count truncation at the first value that would distinguish a u16 cast.
    let mut many = Requirements::default();
    many.libraries.resize_with(65536, || Library { name: 0, text: vec![], versions: vec![] });
    println!(" {}", many.encode().1);
}
