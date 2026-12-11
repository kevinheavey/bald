use bald_ar::{gnu_member_name, long_name_end};
use bald_coff_archive::Archive;
use bald_test_support_codecs::fixtures::archive_member;
use std::{hint::black_box, time::Instant};

fn main() {
    let args: Vec<_> = std::env::args().filter(|arg| arg != "--bench").collect();
    let case = args.get(1).map(String::as_str).unwrap_or("parse-gnu-2048-128");
    let iterations: usize = args.get(2).map(|arg| arg.parse().unwrap()).unwrap_or(1);
    let fields: Vec<_> = case.split('-').collect();
    let count: usize = fields[2].parse().unwrap();
    let length: usize = fields[3].parse().unwrap();
    let find_end =
        if fields[1] == "native" { long_name_end::<b'\n'> as fn(&[u8]) -> Option<usize> } else { long_name_end::<0> };
    let mut table = Vec::new();
    let mut names = Vec::new();
    let mut offsets = Vec::new();
    for i in 0..count {
        let mut name = format!("m_{i:08}");
        while name.len() < length - 2 {
            name.push('x');
        }
        name.push_str(".o");
        assert_eq!(name.len(), length);
        offsets.push(table.len());
        table.extend_from_slice(name.as_bytes());
        table.extend_from_slice(if fields[1] == "ms" { b"\0" } else { b"/\n" });
        names.push(name);
    }
    let mut archive = b"!<arch>\n".to_vec();
    archive_member(&mut archive, "//", &table);
    for &offset in &offsets {
        archive_member(&mut archive, &format!("/{offset}"), b"object");
    }
    let parsed = bald_test_support_par::par(|par| Archive::parse(par, &archive)).unwrap();
    assert_eq!(parsed.members.len(), count + 1);
    assert_eq!(parsed.names.len(), count + 1);
    for (i, &offset) in offsets.iter().enumerate() {
        assert_eq!(find_end(&table[offset..]), Some(length));
        assert_eq!(parsed.names[i + 1], names[i]);
    }
    let fingerprint = parsed
        .names
        .iter()
        .flat_map(|name| name.bytes())
        .fold(0u64, |hash, byte| hash.wrapping_mul(31).wrapping_add(u64::from(byte)));
    drop(parsed);
    let start = Instant::now();
    for _ in 0..iterations {
        if fields[0] == "parse" {
            black_box(bald_test_support_par::par(|par| Archive::parse(par, black_box(&archive))).unwrap());
        } else {
            let table = black_box(table.as_slice());
            let mut sum = 0usize;
            for &offset in &offsets {
                sum += if fields[1] == "native" {
                    gnu_member_name(b"/0", &table[offset..]).unwrap().len()
                } else {
                    long_name_end::<0>(&table[offset..]).unwrap()
                };
            }
            black_box(sum);
        }
    }
    println!(
        "{{\"case\":\"{case}\",\"iterations\":{iterations},\"ns\":{},\"count\":{count},\"length\":{length},\"size\":{},\"fingerprint\":{fingerprint}}}",
        start.elapsed().as_nanos(),
        archive.len()
    );
}
