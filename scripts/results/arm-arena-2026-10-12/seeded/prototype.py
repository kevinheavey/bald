from pathlib import Path
root=Path('/home/user/bald-lo')
p=root/'crates/bald-input-storage/src/lib.rs'
s=p.read_text(); needle='    pub fn install_worker(&self, index: usize) {'
s=s.replace(needle,'''    /// Reserve aligned, huge-page-advised first blocks without changing the
    /// ordinary allocator's mapping policy. This prototype is Linux ARM only.
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    pub fn reserve_huge(storage: LinkStorage, workers: usize) -> Option<Self> {
        const HUGE: usize = 2 << 20;
        const BLOCK: usize = 8 << 20;
        if !matches!(workers, 16 | 32) { return None; }
        let bytes = workers * BLOCK;
        let raw = bald_arena_core::map_anonymous(bytes + HUGE)?;
        let start = raw as usize;
        let base = start.checked_next_multiple_of(HUGE)?;
        let tail = start + bytes + HUGE - base - bytes;
        // SAFETY: trim only the unused ends of our fresh mapping. Storage
        // retains the aligned region and its independent per-worker heads.
        let mapping = unsafe {
            if base > start { libc::munmap(raw.cast(), base - start); }
            if tail > 0 { libc::munmap((base + bytes) as *mut libc::c_void, tail); }
            bald_memory_advice::arena(base as *mut libc::c_void, bytes);
            storage.retain_mapping(Mapping::new(base as *mut u8, bytes, workers))
        };
        let slots = mapping.drop_heads().iter()
            .map(|head| (AtomicBool::new(false), head as *const DropHead as usize)).collect();
        Some(Self { storage, base, block_bytes: BLOCK, slots })
    }

'''+needle); p.write_text(s)
p=root/'crates/bald-input-storage/Cargo.toml';s=p.read_text();s=s.replace('[dependencies]','[dependencies]\nbald-memory-advice = { path = "../bald-memory-advice" }\nlibc.workspace = true');p.write_text(s)
p=root/'crates/bald-native-runtime/src/lib.rs';s=p.read_text();needle='''        } else {
            pool::build_for_link(builder, one_shot && elf_input, estimate.bytes).map(Some)
        }'''; assert needle in s
s=s.replace(needle,'''        } else {
            #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
            if one_shot && elf_input
                && full_input_bytes.is_some_and(|bytes| (1 << 30..2 << 30).contains(&bytes))
                && (512..16384).contains(&parsed.common.inputs.len())
                && matches!(builder.get_num_threads(), 16 | 32)
            {
                let seed = bald_input_storage::CompactArenaSeed::reserve_huge(
                    link_storage.clone(), builder.get_num_threads());
                return_pool_seed_marker();
                pool::build_seeded(builder, seed, false, pool::StartupWait::Backoff).map(Some)
            } else {
                pool::build_for_link(builder, one_shot && elf_input, estimate.bytes).map(Some)
            }
            #[cfg(not(all(target_os = "linux", target_arch = "aarch64")))]
            pool::build_for_link(builder, one_shot && elf_input, estimate.bytes).map(Some)
        }''').replace('                return_pool_seed_marker();\n','');p.write_text(s)
