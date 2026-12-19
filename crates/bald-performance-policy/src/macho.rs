#[derive(Clone, Copy)]
pub struct MachoPolicy {
    definition_filter_min_stub_bytes: usize,
    lazy_archive_min_members: usize,
    incremental_patch_max_permille: u64,
    incremental_patch_always_bytes: u64,
    incremental_patch_max_placed_permille: u64,
    incremental_patch_always_placed_bytes: u64,
    incremental_patch_max_symbol_permille: u64,
    incremental_patch_always_symbols: u64,
}

pub const PRODUCTION: MachoPolicy = MachoPolicy {
    definition_filter_min_stub_bytes: 512 << 10,
    lazy_archive_min_members: 64,
    // A patch's cost grows with the changed bytes and meets a full link's
    // near 18%. A full link also restores the reserves a large patch
    // drains, so patches stop short of that.
    incremental_patch_max_permille: 150,
    // Below this a patch is quick whatever share of the image it is: a
    // small link's fixed costs are small too.
    incremental_patch_always_bytes: 16 << 20,
    // The same bound on the share of the image's placed code (functions
    // with their room) the changed objects held, which debug information
    // does not inflate: ripgrep's release edits replace a third and
    // patched in 41 ms against a 34 ms full link; its dev edits, 0.2%.
    incremental_patch_max_placed_permille: 150,
    // A small image's patch is quick whatever share of its code changes.
    incremental_patch_always_placed_bytes: 1 << 20,
    // The same bound on the share of the image's symbols the objects a
    // patch places define and use, closure and all: placing, the symbol
    // table and the export trie cost a patch per symbol, several times
    // what they cost a full link. With the fixed cost of a patch taken
    // out (the export trie spliced, retention proved from the state),
    // patches cost ~60-100 ms and 5-8 ms per thousand symbols on ruff,
    // typst and rust-analyzer (December 19 series), and lost to the full
    // link from 2.8%, 4.8% and 2.7%; a decline adds 40-140 ms to the full
    // link. Over the three series' patches, a 6% bound cost nothing more
    // than declining exactly the losers would, 8% 67 ms (a 6.5% patch on
    // rust-analyzer), and 5% or less declined winners.
    incremental_patch_max_symbol_permille: 60,
    incremental_patch_always_symbols: 5_000,
};

impl MachoPolicy {
    /// Small archives do not amortize the extra symbol-summary pass and
    /// selected-member scheduling. Keep their existing eager parser.
    #[inline]
    pub fn lazy_archive_symbols(self, members: usize) -> bool {
        members >= self.lazy_archive_min_members
    }

    /// Whether an incremental patch of `changed` object bytes, out of the
    /// `total` the image was linked from, beats linking it in full. A large
    /// edit also drains the image's reserves, which a full link restores.
    #[inline]
    pub fn incremental_patch_pays(self, changed: u64, total: u64) -> bool {
        total == 0
            || changed <= self.incremental_patch_always_bytes
            || changed.saturating_mul(1000) <= total.saturating_mul(self.incremental_patch_max_permille)
    }

    /// Whether a patch replacing objects that held `changed` of the
    /// `total` bytes of code the image places (with their room) beats a
    /// full link.
    #[inline]
    pub fn incremental_patch_pays_placed(self, changed: u64, total: u64) -> bool {
        total <= self.incremental_patch_always_placed_bytes
            || changed.saturating_mul(1000) <= total.saturating_mul(self.incremental_patch_max_placed_permille)
    }

    /// Whether a patch placing objects of `symbols` symbol-table entries,
    /// out of the `total` the image holds, beats a full link.
    #[inline]
    pub fn incremental_patch_pays_symbols(self, symbols: u64, total: u64) -> bool {
        symbols <= self.incremental_patch_always_symbols
            || symbols.saturating_mul(1000) <= total.saturating_mul(self.incremental_patch_max_symbol_permille)
    }

    #[inline]
    pub fn filter_stub_definitions(self, stub_bytes: usize) -> bool {
        stub_bytes >= self.definition_filter_min_stub_bytes
    }
}

#[cfg(test)]
mod tests {
    use super::PRODUCTION;

    #[test]
    fn incremental_patches_stop_short_of_the_break_even_share() {
        let total = 644 << 20;
        // A few codegen units, as most edits change.
        assert!(PRODUCTION.incremental_patch_pays(600 << 10, total));
        // rust-analyzer's 231-unit edit, a tenth of the objects.
        assert!(PRODUCTION.incremental_patch_pays(64_718_112, 643_644_504));
        assert!(!PRODUCTION.incremental_patch_pays(total / 5, total));
        // A small link patches even when one object is much of it.
        assert!(PRODUCTION.incremental_patch_pays(40 << 10, 100 << 10));
        // A state from before the total was recorded never refuses.
        assert!(PRODUCTION.incremental_patch_pays(u64::MAX, 0));
    }

    #[test]
    fn incremental_patches_stop_short_of_the_break_even_placed_share() {
        // ripgrep's dev edits: a few codegen units.
        assert!(PRODUCTION.incremental_patch_pays_placed(27_907, 13_569_776));
        // Its release edits rewrite most of the crate: a patch lost to a full link.
        assert!(!PRODUCTION.incremental_patch_pays_placed(1_570_624, 4_643_364));
        // A small image patches whatever share of it changes.
        assert!(PRODUCTION.incremental_patch_pays_placed(600 << 10, 900 << 10));
        // rust-analyzer's closures: 57k of 1.03M symbols won by 10 ms, 66.6k
        // lost by 200; typst's 28k of 563k lost by less than a decline adds.
        assert!(PRODUCTION.incremental_patch_pays_symbols(56_953, 1_023_914));
        assert!(!PRODUCTION.incremental_patch_pays_symbols(66_614, 1_025_475));
        assert!(PRODUCTION.incremental_patch_pays_symbols(28_205, 562_901));
        // Small images always patch.
        assert!(PRODUCTION.incremental_patch_pays_symbols(900, 1_000));
    }
}
