use bald_elf_abi::Rela;
use bald_failure::{Done, Failure::Unproven};
use bald_icf_types::{Target, target_record::TargetBuilder};

/// On AArch64 even an IFUNC's target depends only on the symbol and
/// addend. An address often takes two adjacent relocations. The sites
/// and kinds are already fingerprinted and checked in refinement.
#[inline(always)]
pub(super) fn aarch64<T: Copy>(
    mut rows: &[T],
    decode: impl Fn(T) -> Rela,
    mut resolve: impl FnMut(&Rela) -> Option<Target>,
    targets: &mut TargetBuilder<'_>,
) -> Done {
    while let Some((&head, rest)) = rows.split_first() {
        let rela = decode(head);
        let target = resolve(&rela).ok_or(Unproven)?;
        if let Some((&next, tail)) = rest.split_first()
            && same(&rela, &decode(next))
        {
            targets.push_twice(target);
            rows = tail;
        } else {
            targets.push(target);
            rows = rest;
        }
    }
    Ok(())
}

#[inline]
fn same(first: &Rela, next: &Rela) -> bool {
    first.sym() == next.sym() && first.r_addend == next.r_addend
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_elf_types::{R_AARCH64_ADD_ABS_LO12_NC, R_AARCH64_ADR_PREL_PG_HI21, R_AARCH64_CALL26};
    use bald_icf_types::target_record::TargetContext;
    use bald_reloc_records::CompactRela;

    #[test]
    fn only_equal_symbols_and_addends_share_resolution() {
        let row = |offset, kind: u32, symbol: u32, addend| Rela {
            r_offset: offset,
            r_info: (u64::from(symbol) << 32) | u64::from(kind),
            r_addend: addend,
        };
        let page = R_AARCH64_ADR_PREL_PG_HI21;
        let low = R_AARCH64_ADD_ABS_LO12_NC;
        let rows = [
            row(0, page, 1, -8),
            row(4, low, 1, -8),
            row(8, page, 2, 0),
            row(12, low, 2, 4),
            row(16, page, 3, 4),
            row(20, low, 3, 4),
            row(24, R_AARCH64_CALL26, 3, 4),
        ];
        let ctx = TargetContext::new([]).unwrap();
        let symbol = |r: &Rela| Target::Global(r.sym(), r.r_addend as u64);
        let mut expected = TargetBuilder::with_capacity(0, &ctx);
        for r in &rows {
            expected.push(symbol(r));
        }
        let compact = rows.map(|r| CompactRela::encode(r).unwrap());
        for full in [true, false] {
            let mut visits = Vec::new();
            let resolve = |r: &Rela| {
                visits.push(r.r_offset);
                Some(symbol(r))
            };
            let mut got = TargetBuilder::with_capacity(0, &ctx);
            if full {
                aarch64(&rows, |r| r, resolve, &mut got).unwrap();
            } else {
                aarch64(&compact, CompactRela::decode, resolve, &mut got).unwrap();
            }
            assert_eq!(visits, [0, 8, 12, 16, 24]);
            assert_eq!(got.len(), rows.len());
            assert_eq!(got.seed(), expected.seed());
            for (&actual, &want) in got.iter().zip(expected.iter()) {
                assert!(actual.same_static(want, &ctx));
            }
        }
        let mut got = TargetBuilder::with_capacity(0, &ctx);
        assert!(aarch64(&rows, |r| r, |r| (r.sym() != 2).then(|| symbol(r)), &mut got).is_err());
        assert_eq!(got.len(), 2);
    }
}
