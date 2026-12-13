use bald_input_storage::LinkStorage;
use bald_lto_abi::{LDPR_PREVAILING_DEF, LDPR_PREVAILING_DEF_IRONLY, LDPR_PREVAILING_DEF_IRONLY_EXP};
use bald_lto_resolution::Resolutions;
pub fn version_definitions<'link, 'names>(
    storage: &'link LinkStorage,
    resolutions: &Resolutions<'_>,
    all: bool,
    provided: impl Iterator<Item = &'names [u8]>,
) -> Vec<&'link [u8]> {
    let provided: rustc_hash::FxHashSet<_> = provided.collect();
    resolutions
        .rows()
        .iter()
        .flat_map(|(claim, values)| {
            claim
                .symbols
                .iter()
                .zip(values)
                .filter(|(symbol, resolution)| {
                    (all || provided.contains(symbol.name.as_slice()))
                        && matches!(
                            **resolution,
                            LDPR_PREVAILING_DEF | LDPR_PREVAILING_DEF_IRONLY | LDPR_PREVAILING_DEF_IRONLY_EXP
                        )
                })
                .map(|(symbol, _)| storage.retain(symbol.name.clone()).as_slice())
        })
        .collect()
}
