from pathlib import Path
p=Path('/home/user/bald-lo/crates/bald-input-storage/src/lib.rs');s=p.read_text()
needle='    pub fn reserve_huge(storage: LinkStorage, workers: usize) -> Option<Self> {'
assert needle in s
s=s.replace(needle,'    #[cold]\n    #[inline(never)]\n'+needle)
needle='        const BLOCK: usize = 8 << 20;\n'
assert needle in s
s=s.replace(needle,needle+'''        // Other ARM base-page sizes have different PMD huge-page geometry.
        // SAFETY: sysconf reads the process's base-page size, without pointers.
        if unsafe { libc::sysconf(libc::_SC_PAGESIZE) } != 4096 {
            return None;
        }
''')
needle='    fn huge_seed_has_aligned_disjoint_zeroed_worker_blocks() {\n        let storage = LinkStorage::new();'
assert needle in s
s=s.replace(needle,needle+'''
        // SAFETY: sysconf reads a scalar process property.
        if unsafe { libc::sysconf(libc::_SC_PAGESIZE) } != 4096 {
            assert!(CompactArenaSeed::reserve_huge(storage, 16).is_none());
            return;
        }''');p.write_text(s)
