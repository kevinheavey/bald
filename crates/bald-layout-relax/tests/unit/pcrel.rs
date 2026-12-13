use super::*;
use bald_elf_types::{R_RISCV_GOT_HI20, R_RISCV_TLS_GD_HI20, R_RISCV_TLS_GOT_HI20};

fn symbol(st_shndx: u16, st_value: u64) -> Sym {
    Sym { st_name: 0, st_info: 0, st_other: 0, st_shndx, st_value, st_size: 0 }
}

fn rela(r_offset: u64, kind: u32, symbol: u32) -> Rela {
    Rela { r_offset, r_info: (u64::from(symbol) << 32) | u64::from(kind), r_addend: 0 }
}

#[test]
fn pcrel_index_preserves_aliases_multiple_lows_and_section_boundaries() {
    let symbols = [symbol(3, 8), symbol(3, 8), symbol(4, 8), symbol(3, 40)];
    let mut relas = vec![
        rela(8, R_RISCV_PCREL_HI20, 0),
        rela(64, R_RISCV_GOT_HI20, 0),
        rela(16, R_RISCV_TLS_GOT_HI20, 0),
        rela(20, R_RISCV_TLS_GD_HI20, 0),
        rela(24, R_RISCV_PCREL_LO12_I, 0),
        rela(28, R_RISCV_PCREL_LO12_S, 1),
        rela(32, R_RISCV_PCREL_LO12_I, 2),  // label in another section
        rela(36, R_RISCV_PCREL_LO12_I, 99), // invalid symbol is not indexed
        rela(44, R_RISCV_PCREL_LO12_I, 3),
        rela(48, R_RISCV_LO12_I, 0), // absolute low part is unrelated
    ];
    for _ in 0..relas.len() {
        relas.rotate_left(1);
        let pairs = PcRelPairs::new(&Relocations::Full(&relas), (&symbols, &[]), 3);
        let mut lows: Vec<_> = pairs.lows_at(8).collect();
        lows.sort_unstable();
        assert_eq!(lows, [24, 28]);
        assert_eq!(pairs.lows_at(40).collect::<Vec<_>>(), [44]);
        assert!(pairs.lows_at(0).next().is_none());
        assert!(pairs.lows_at(9).next().is_none());
        assert!(pairs.lows_at(41).next().is_none());
    }
}
#[test]
fn dense_and_sparse_pairs_match_unindexed_lookup_at_boundaries() {
    for labels in [
        [8, 16, 24, 40],
        [2, 12, 22, 32],
        [4, 16, 28, 40],
        [8, 24, 40, 56],
        [9, 17, 25, 41],
        [8, 16, 24, 1 << 40],
        [u64::MAX - 25, u64::MAX - 17, u64::MAX - 9, u64::MAX - 1],
        [u64::MAX - 13, u64::MAX - 1, u64::MAX - 9, u64::MAX - 5],
    ] {
        let symbols = labels.map(|value| symbol(3, value));
        let mut relas = Vec::new();
        for (symbol, &label) in labels.iter().enumerate() {
            relas.push(rela(label, R_RISCV_PCREL_HI20, 0));
            relas.push(rela(label.wrapping_add(4), R_RISCV_PCREL_LO12_I, symbol as u32));
        }
        relas.push(rela(128, R_RISCV_PCREL_LO12_S, 0));
        relas.push(rela(labels[1].wrapping_add(4), R_RISCV_GOT_HI20, 0));
        for _ in 0..relas.len() {
            relas.rotate_left(1);
            let pairs = PcRelPairs::new(&Relocations::Full(&relas), (&symbols, &[]), 3);
            if labels == [8, 24, 40, 56] {
                assert!(matches!(&pairs.lows, LabelIndex::Dense(_)));
            }
            for query in labels.into_iter().flat_map(|label| [label, label ^ 1]) {
                let collision = relas.iter().any(|r| r.r_offset == query.wrapping_add(4) && is_pcrel_hi20(r.rtype()));
                let mut expected: Vec<_> = relas
                    .iter()
                    .filter(|r| !collision && pcrel_low_label(r, (&symbols, &[]), 3) == Some(query))
                    .map(|r| r.r_offset as u32)
                    .collect();
                let mut actual: Vec<_> = pairs.lows_at(query).collect();
                expected.sort_unstable();
                actual.sort_unstable();
                assert_eq!(actual, expected, "labels={labels:?}, query={query}");
            }
        }
    }
}

#[test]
fn small_and_indexed_pairs_share_alias_and_collision_rules() {
    let symbols = [symbol(3, 8), symbol(3, 8), symbol(4, 8)];
    for length in [8, 9] {
        for collision in [
            None,
            Some(R_RISCV_PCREL_HI20),
            Some(R_RISCV_GOT_HI20),
            Some(R_RISCV_TLS_GOT_HI20),
            Some(R_RISCV_TLS_GD_HI20),
        ] {
            let mut relas = vec![
                rela(8, R_RISCV_PCREL_HI20, 0),
                rela(16, R_RISCV_PCREL_LO12_I, 0),
                rela(20, R_RISCV_PCREL_LO12_S, 1),
                rela(24, R_RISCV_PCREL_LO12_I, 2),
                rela(28, R_RISCV_PCREL_LO12_I, 99),
            ];
            if let Some(kind) = collision {
                relas.push(rela(12, kind, 0));
            }
            relas.resize_with(length, || rela(40, R_RISCV_RELAX, 0));
            let mut cache = None;
            for _ in 0..2 {
                let mut rebases = Vec::new();
                assert_eq!(
                    collect_pcrel_rebases(&Relocations::Full(&relas), (&symbols, &[]), 3, 8, &mut cache, &mut rebases),
                    collision.is_none()
                );
                rebases.sort_unstable_by_key(|e| e.0);
                assert_eq!(rebases, if collision.is_some() { vec![] } else { vec![(16, GP_REG), (20, GP_REG)] });
            }
        }
    }
}
