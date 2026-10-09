"""Reconstruct source variants against the recorded base; run from repo root."""
from pathlib import Path
import json,sys,subprocess
BASE='ca2ca3ee42a987f1a26db94f546df91f1a34207c'
paths=['Cargo.lock', 'crates/bald-input/src/lib.rs', 'crates/bald-input-dedup/Cargo.toml', 'crates/bald-input-dedup/src/lib.rs', 'crates/bald-pool-policy/src/lib.rs', 'crates/bald-pool-topology/src/lib.rs', 'crates/bald-layout-bin-merge-core/src/lib.rs', 'crates/bald-layout-bin-merge-core/src/long_table.rs']
base={p:subprocess.check_output(['git','show',BASE+':'+p],text=True) for p in paths}
new={}
patch=Path('scripts/results/large-cpp-optimization-2026-09-20/archive-scans-source.patch').read_text()
for part in patch.split('diff --git '):
 if part.startswith('a/crates/bald-input-dedup/src/archive'):
  path=part.splitlines()[0].split(' b/')[1]
  new[path]=''.join(line[1:]+'\n' for line in part.splitlines() if line.startswith('+') and not line.startswith('+++'))
flags=set('' if sys.argv[1]=='base' else sys.argv[1])
assert flags <= set('awp'), 'Use base or a combination of a, w, p'
for p,text in base.items(): Path(p).write_text(text)
for p in new: Path(p).unlink(missing_ok=True)
def edit(path, old, new):
 p=Path(path); s=p.read_text(); assert old in s,(path,old); p.write_text(s.replace(old,new))
if 'a' in flags:
 for p,s in new.items(): Path(p).write_text(s)
 p='crates/bald-input-dedup/Cargo.toml'
 deps=['anyhow.workspace = true','rayon.workspace = true']+ [f'{n} = {{ path = "../{n}" }}' for n in ['bald-input-archive','bald-input-cache-state','bald-input-load','bald-input-parse','bald-input-scan','bald-input-storage','bald-performance-policy']]
 edit(p,'[dependencies]','[dependencies]\n'+'\n'.join(deps))
 edit('crates/bald-input-dedup/src/lib.rs','use bald_input_types::RawInput;', 'pub mod archive;\npub mod archive_scans;\n\nuse bald_input_types::RawInput;')
 p=Path('crates/bald-input/src/lib.rs'); s=p.read_text()
 s=s.replace('use bald_input_archive as archive;', 'use bald_input_dedup::archive_scans::ArchiveScans;')
 s=s.replace('    prefer_known_len: bool,\n}', '    prefer_known_len: bool,\n    scans: ArchiveScans<\'link>,\n}')
 s=s.replace('        prefer_known_len,\n    };','        prefer_known_len,\n        scans: ArchiveScans::new(paths.iter().filter(|p| !p.whole_archive && !p.binary).map(|p| p.path)),\n    };')
 start=s.index("fn expand_archive<'link>("); end=s.index("fn expand_shared_object<'link>(",start)
 s=s[:start]+s[end:]
 for thin,kind in [('false','Archive'),('true','ThinArchive')]:
  s=s.replace(f'Kind::{kind} => expand_archive(context.input, path, data, {thin}, whole_archive),',f'Kind::{kind} => bald_input_dedup::archive::expand(context.input, path, data, &context.scans, {thin}, whole_archive).map(|out| RawGroup::Many(out.units, out.object_bytes)),')
 p.write_text(s)
if 'w' in flags:
 p='crates/bald-pool-policy/src/lib.rs'
 edit(p,'cores: if bytes >= 2 << 30 { 32 }','cores: if bytes >= 2 << 30 { 48 }')
 edit(p,'let workers = 32.min(capacity);','let workers = 48.min(capacity);')
 edit(p,'let workers = if bytes >= 2 << 30 {\n            32','let workers = if bytes >= 2 << 30 {\n            if capacity >= 48 { 48 } else { 32 }')
 edit(p,'PRODUCTION.full_input_single_pool(bytes, 48), Some(32)','PRODUCTION.full_input_single_pool(bytes, 48), Some(48)')
 edit(p,'Some(capacity.min(32))','Some(capacity.min(48))')
 edit(p,'assert_eq!(route.cores, 32);','assert_eq!(route.cores, 48);')
 p='crates/bald-pool-topology/src/lib.rs'
 edit(p,'budget of 16–32','budget of 16–48')
 edit(p,'cores.clamp(16, 32)','cores.clamp(16, 48)')
if 'p' in flags:
 p='crates/bald-layout-bin-merge-core/src/long_table.rs'
 edit(p,'    #[inline]\n    pub fn get_or_insert', '''    /// Hint matching stored strings; exact lookup still determines identity.
    #[inline]
    pub fn prefetch_stored(&self, hash: u64, len: u32) {
        #[cfg(target_arch = "x86_64")]
        if len >= 32 {
            let mut index = hash as usize & (self.slots.len() - 1);
            loop {
                let slot = &self.slots[index];
                if slot.pointer.is_null() { break; }
                if slot.hash == hash && slot.len == len {
                    // SAFETY: nonempty slots retain validated slices for 'link;
                    // both hints lie inside the stored fragment.
                    unsafe {
                        use core::arch::x86_64::{_mm_prefetch, _MM_HINT_T0};
                        _mm_prefetch(slot.pointer.cast(), _MM_HINT_T0);
                        if len > 64 { _mm_prefetch(slot.pointer.add(64).cast(), _MM_HINT_T0); }
                    }
                }
                index = (index + 1) & (self.slots.len() - 1);
            }
        }
        #[cfg(not(target_arch = "x86_64"))]
        let _ = (hash, len);
    }

    #[inline]
    pub fn get_or_insert''')
 edit('crates/bald-layout-bin-merge-core/src/lib.rs','            table.prefetch(next.h);','            table.prefetch(next.h);\n            table.prefetch_stored(next.h, next.len);')
 # Exercise collision chains and misses before and after table growth.
 edit(p,'        for (i, value) in data.iter().enumerate().rev() {','        table.prefetch_stored(7, 97);\n        table.prefetch_stored(7, 0);\n        table.prefetch_stored(8, 97);\n        for (i, value) in data.iter().enumerate().rev() {')
