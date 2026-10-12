from pathlib import Path
import tarfile
root=Path('/home/user/bald-arm-current-seed');a=tarfile.open('/home/user/bald-arm-current-seed-base.tar')
for p in ['Cargo.lock','crates/bald-input-storage/Cargo.toml','crates/bald-input-storage/src/lib.rs','crates/bald-native-runtime/src/lib.rs','crates/bald-memory-advice/src/lib.rs']:(root/p).write_bytes(a.extractfile(p).read())
p=root/'crates/bald-input-storage/src/lib.rs';s=p.read_text();needle='    pub fn install_worker(&self, index: usize) {';assert needle in s
s=s.replace(needle,'''    /// The retained anonymous range, for nondestructive OS page advice.
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    pub fn mapping_range(&self) -> (*mut u8, usize) {
        (self.base as *mut u8, self.slots.len() * self.block_bytes)
    }

'''+needle)
s=s.replace('for (workers, block_bytes) in [(8, 256 * 1024), (16, 512 * 1024)] {','for (workers, block_bytes) in [(8, 256 * 1024), (16, 512 * 1024), (8, 8 << 20)] {');p.write_text(s)
p=root/'crates/bald-memory-advice/src/lib.rs';s=p.read_text();needle='#[cfg(test)]\nmod tests {';assert needle in s
s=s.replace(needle,'''/// Whether the ARM seed policy's 2-MiB huge-page geometry applies.
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
#[cold]
#[inline(never)]
pub fn arm_seed_page_size_supported() -> bool {
    // SAFETY: sysconf reads a scalar process property without pointers.
    unsafe { libc::sysconf(libc::_SC_PAGESIZE) == 4096 }
}

'''+needle);p.write_text(s)
p=root/'crates/bald-native-runtime/src/lib.rs';s=p.read_text();needle='''        } else {
            pool::build_for_link(builder, one_shot && elf_input, estimate.bytes).map(Some)
        }''';assert needle in s
s=s.replace(needle,'''        } else {
            #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
            let builder = if one_shot && elf_input
                && full_input_bytes.is_some_and(|bytes| (1 << 30..2 << 30).contains(&bytes))
                && (512..16384).contains(&parsed.common.inputs.len())
                && matches!(builder.get_num_threads(), 16 | 32)
            {
                arm_seeded_builder(builder, link_storage)
            } else { builder };
            pool::build_for_link(builder, one_shot && elf_input, estimate.bytes).map(Some)
        }''')
s+='''
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
#[cold]
#[inline(never)]
fn arm_seeded_builder(
    builder: rayon::ThreadPoolBuilder,
    storage: &bald_input_storage::LinkStorage,
) -> rayon::ThreadPoolBuilder {
    let workers = builder.get_num_threads();
    if !matches!(workers, 16 | 32) || !bald_memory_advice::arm_seed_page_size_supported() {
        return builder;
    }
    let groups: Option<Vec<_>> = (0..workers / 8)
        .map(|_| bald_input_storage::CompactArenaSeed::reserve_with_block(storage.clone(), 8, 8 << 20))
        .collect();
    let Some(groups) = groups else { return builder; };
    // Validate every region before consuming any of the shared advice quota.
    if groups.iter().any(|seed| !(seed.mapping_range().0 as usize).is_multiple_of(2 << 20)) {
        return builder;
    }
    for seed in &groups {
        let (address, bytes) = seed.mapping_range();
        // SAFETY: each seed retains a fresh aligned mapping. Advice changes
        // backing policy without reading, writing or discarding its contents.
        unsafe { bald_memory_advice::arena(address.cast(), bytes); }
    }
    let groups = std::sync::Arc::new(groups);
    builder.start_handler(move |index| {
        if let Some(seed) = groups.get(index / 8) { seed.install_worker(index % 8); }
    })
}
''';p.write_text(s)
