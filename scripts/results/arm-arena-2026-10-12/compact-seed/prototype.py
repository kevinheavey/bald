from pathlib import Path
import tarfile
root=Path('/home/user/bald-lo')
a=tarfile.open('/home/user/bald-arm-arena-evidence/bald-arm-arena-base.tar')
paths=['Cargo.lock','crates/bald-input-storage/Cargo.toml','crates/bald-input-storage/src/lib.rs','crates/bald-native-runtime/src/lib.rs','crates/bald-memory-advice/src/lib.rs']
for p in paths: (root/p).write_bytes(a.extractfile(p).read())
p=root/'crates/bald-input-storage/src/lib.rs';s=p.read_text();needle='    pub fn install_worker(&self, index: usize) {';assert needle in s
s=s.replace(needle,'''    /// The anonymous range retained by this seed, for nondestructive OS advice.
    /// Its lifetime is owned by the link storage retained in this initializer.
    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    pub fn mapping_range(&self) -> (*mut u8, usize) {
        (self.base as *mut u8, self.slots.len() * self.block_bytes)
    }

'''+needle)
s=s.replace('for (workers, block_bytes) in [(8, 256 * 1024), (16, 512 * 1024)] {','for (workers, block_bytes) in [(8, 256 * 1024), (16, 512 * 1024), (16, 2 << 20), (32, 2 << 20)] {');p.write_text(s)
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
            if one_shot && elf_input
                && full_input_bytes.is_some_and(|bytes| (1 << 30..2 << 30).contains(&bytes))
                && (512..16384).contains(&parsed.common.inputs.len())
                && matches!(builder.get_num_threads(), 16 | 32)
                && bald_memory_advice::arm_seed_page_size_supported()
            {
                let seed = bald_input_storage::CompactArenaSeed::reserve_with_block(
                    link_storage.clone(), builder.get_num_threads(), 2 << 20)
                    .filter(|seed| {
                        let (address, bytes) = seed.mapping_range();
                        if !(address as usize).is_multiple_of(2 << 20) { return false; }
                        // SAFETY: this seed retains the fresh page-aligned mapping;
                        // advice changes backing policy without accessing its bytes.
                        unsafe { bald_memory_advice::arena(address.cast(), bytes); }
                        true
                    });
                pool::build_seeded(builder, seed, false, pool::StartupWait::Backoff).map(Some)
            } else {
                pool::build_for_link(builder, one_shot && elf_input, estimate.bytes).map(Some)
            }
            #[cfg(not(all(target_os = "linux", target_arch = "aarch64")))]
            pool::build_for_link(builder, one_shot && elf_input, estimate.bytes).map(Some)
        }''');p.write_text(s)
