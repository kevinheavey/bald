//! Include names whose reverse keys collide, duplicates, short tails and
//! non-UTF-8. Check the reported offsets against the original table order.
use bald_coff_tail_merge::merge_strings;
use bald_par::Par;

fn check(par: &Par, names: &[Vec<u8>]) {
    let mut input = vec![0; 4];
    for name in names {
        input.extend_from_slice(name);
        input.push(0);
    }
    let len = input.len() as u32;
    input[..4].copy_from_slice(&len.to_le_bytes());
    let (packed, offsets) = merge_strings(par, &input);
    assert_eq!(offsets.len(), names.len());
    for (name, &offset) in names.iter().zip(&offsets) {
        let start = offset as usize;
        assert!(start >= 4);
        assert_eq!(&packed[start..start + name.len()], name.as_slice());
        assert_eq!(packed[start + name.len()], 0);
    }
    println!("{:?} {:?}", packed, offsets);
}

fn main() {
    Par::enter(|par| {
        let mut names = Vec::new();
        check(par, &names);
        for &name in &[b"foo".as_slice(), b"boofoo", b"oo", b"foo", b"\xffboofoo", b"foo\xff", b"\xff"] {
            names.push(name.to_vec());
            check(par, &names);
        }
        for size in 1..=33 {
            let tail = vec![b'x'; size];
            for head in [b"".as_slice(), b"a", b"aaa", b"aa", b"\xff", b"\x80"] {
                let mut name = head.to_vec();
                name.extend_from_slice(&tail);
                names.push(name);
            }
        }
        check(par, &names);
        names.reverse();
        check(par, &names);
        for byte in 1..=255u8 {
            names.push(vec![byte]);
        }
        check(par, &names);
    });
}
