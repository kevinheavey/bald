// Relocations scatter into disjoint partitions of an UninitVec. Include
// a trailing partial chunk and each side of the 16384-record boundary.
use bald_elf_types::Arch;
use bald_output_reloc_order::sort;
use bald_par::Par;

fn main() {
    for workers in [1, 2, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        Par::install(&pool, |par| {
            for (arch, width, resolver) in [(Arch::X86, 8, 42u32), (Arch::X86_64, 24, 37)] {
                for len in [0, 1, 16383, 16384, 16385, 100001] {
                    let mut input = Vec::new();
                    let mut expected = [Vec::new(), Vec::new(), Vec::new()];
                    for i in 0..len {
                        let class = (i * 37 + i / 19) % 3;
                        let kind = [8, 1, resolver][class];
                        let mut record = [0u8; 24];
                        record[..4].copy_from_slice(&(i as u32).to_le_bytes());
                        let info = if width == 8 { 4 } else { 8 };
                        record[info..info + 4].copy_from_slice(&kind.to_le_bytes());
                        record[16..24].copy_from_slice(&(!(i as u64)).to_le_bytes());
                        expected[class].extend_from_slice(&record[..width]);
                        input.extend_from_slice(&record[..width]);
                    }
                    let mut output = vec![0xa5u8];
                    output.extend_from_slice(&input);
                    output.push(0x5a);
                    for _ in 0..2 {
                        sort(par, &mut output[1..1 + input.len()], arch, &[], false, false);
                        let mut offset = 1;
                        for group in &expected {
                            let end = offset + group.len();
                            assert_eq!(&output[offset..end], group.as_slice());
                            offset = end;
                        }
                        assert_eq!(offset, output.len() - 1);
                        assert_eq!(output[0], 0xa5);
                        assert_eq!(output[offset], 0x5a);
                    }
                }
            }
        });
    }
    println!("stable REL and RELA");
}
