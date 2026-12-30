//! A real >4 GiB C2 serialization with sparse scratch objects. The filler
//! sections are removable. Code in the first object reads a live DATA
//! symbol in the last one, so the test checks relocation after splitting.
#![cfg(all(target_os = "linux", target_pointer_width = "64"))]
use std::io::{Seek, SeekFrom, Write};
use std::process::Command;

fn put(data: &mut [u8], at: usize, value: u32) {
    data[at..at + 4].copy_from_slice(&value.to_le_bytes());
}
fn word(data: &[u8], at: usize) -> usize {
    u32::from_le_bytes(data[at..at + 4].try_into().unwrap()) as usize
}

#[test]
#[ignore = "allocates 5.2 GiB, run in the MSVC workflow"]
fn large_coff_partitions_link_and_resolve_external_data() {
    const FILL: usize = 1050 * 1024 * 1024;
    const HEADER: usize = 20 + 7 * 40;
    let mut headers = vec![0; HEADER];
    put(&mut headers, 0, 0x0007_8664);
    put(&mut headers, 12, 2);
    let mut blocks = vec![[FILL, 0]; 7];
    blocks[0] = [7, 10];
    blocks[6] = [4, 0];
    let mut offset = HEADER;
    for (i, [raw, rel]) in blocks.iter().copied().enumerate() {
        let at = 20 + i * 40;
        headers[at..at + 5].copy_from_slice(if i == 0 { b".text" } else { b".data" });
        put(&mut headers, at + 16, raw as u32);
        put(&mut headers, at + 20, offset as u32);
        offset += raw;
        if rel != 0 {
            put(&mut headers, at + 24, offset as u32);
            headers[at + 32] = 1;
            offset += rel;
        }
        put(
            &mut headers,
            at + 36,
            match i {
                0 => 0x60500020,
                6 => 0xc0300040,
                _ => 0x40300840,
            },
        );
    }
    let mut symbols = [0; 36];
    for (i, name, section) in [(0, b"start".as_slice(), 1), (18, b"value", 7)] {
        symbols[i..i + 5].copy_from_slice(name);
        symbols[i + 12] = section;
        symbols[i + 16] = 2;
    }
    let bytes = bald_c2_coff::emit(
        &mut headers,
        20,
        offset,
        [&symbols, &4u32.to_le_bytes()],
        || blocks,
        |i, rel, out| {
            match (i, rel) {
                (0, false) => out.extend_from_slice(&[0x8b, 5, 0, 0, 0, 0, 0xc3]),
                (0, true) => out.extend_from_slice(&[2, 0, 0, 0, 1, 0, 0, 0, 4, 0]),
                (6, false) => out.extend_from_slice(&42u32.to_le_bytes()),
                (_, false) => out.resize(out.len() + FILL, 0),
                _ => unreachable!(),
            }
            Ok(())
        },
        true,
    )
    .unwrap();
    assert!(bytes.len() > u32::MAX as usize);
    let broken = bytes[bytes.len() - 32..].to_vec();
    assert!(bald_c2_coff::parts(&broken).is_err());
    let parts = bald_c2_coff::parts(&bytes).unwrap().unwrap();
    assert_eq!(parts.len(), 4);
    let dir = tempfile::tempdir().unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_bald-pe"));
    cmd.current_dir(dir.path()).args([
        "--flavor",
        "lld-link",
        "/entry:start",
        "/nodefaultlib",
        "/subsystem:console",
        "/out:app.exe",
    ]);
    for (i, part) in parts.iter().enumerate() {
        let name = format!("p{i}.obj");
        let mut f = std::fs::File::create(dir.path().join(&name)).unwrap();
        f.set_len(part.len() as u64).unwrap();
        // Write the real header, relocation, symbol and string bytes. The
        // omitted sparse intervals contain only zero-initialized filler.
        if i == 0 {
            f.write_all(&part[..HEADER + 17]).unwrap();
            let at = word(part, 8);
            f.seek(SeekFrom::Start(at as u64)).unwrap();
            f.write_all(&part[at..]).unwrap();
        } else if part.len() >= FILL {
            f.write_all(&part[..part.len() - FILL]).unwrap();
        } else {
            f.write_all(part).unwrap();
        }
        cmd.arg(name);
    }
    drop(bytes);
    assert!(cmd.status().unwrap().success());
    let exe = std::fs::read(dir.path().join("app.exe")).unwrap();
    let pe = word(&exe, 60);
    let entry = word(&exe, pe + 40);
    let file_offset = |rva| {
        exe[pe + 24 + 240..]
            .as_chunks::<40>()
            .0
            .iter()
            .find_map(|h| {
                let delta = usize::checked_sub(rva, word(h, 12))?;
                (delta < word(h, 8)).then(|| word(h, 20) + delta)
            })
            .unwrap()
    };
    let start = file_offset(entry);
    let data = (entry as i64 + 6 + i64::from(word(&exe, start + 2) as i32)) as usize;
    assert_eq!(word(&exe, file_offset(data)), 42);
}
