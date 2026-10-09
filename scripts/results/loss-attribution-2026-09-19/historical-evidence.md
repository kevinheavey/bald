# 55690f2a:BENCHMARKS.md

The corrected captured corpus has no missing-input shrinkage: all **126**
semantically comparable links completed five paired rounds; the same 12
`-rdynamic` cases remain excluded because Wild's output semantics are wrong.
Bald wins 126/126. `Bald/Wild` is **0.47574 geomean** and 0.46631 median—that
is 52.43% lower equal-workload latency. The closest rows are Doxygen 0.89327
(10.67% lower latency), cargo-udeps 0.85846, and btop 0.84206. The preceding
round-289 direct-compiler report was 0.49586 on the same 126 rows; removing the
remaining fixed driver term improves the measured ratio by 4.06%. Generic
captured outputs are still validated as successful nonempty ELF files rather
than executed with application-specific arguments, so canonical behavioral
claims remain confined to the fixed scorecard. The raw report is
`/tmp/bald-accounting-final-direct-linker-5.json`.

Accordingly, old captured-application absolute times and exact ratios, old
scorecard CPU/RSS columns, old edited-relink numbers, schema-v6 LTO totals, and
Wild profiles trained with the fork are superseded. The broad wall-latency
conclusion survives, but those measurements must not be mixed with schema-v7,
direct-linker, source/corpus-keyed results.


# 5893102b:BENCHMARKS.md

## Update - 2026-08-25 (round 372): stop hashing the entire displaced-symbol history

Restoring the 144-application corpus exposed a scale failure outside the giant
merge workload. UV extracts 8,390 object files and resolution records 170,351
positional demands displaced by later definitions. Dynamic layout needs only
the tiny intersection of that history with names supplied by an explicit DSO;
for UV the intersection is empty and the final event stream has only 319
ordinary import events. Nevertheless, the old large-side intersection built
an `FxHashMap` by hashing the full symbol name for all 170,351 history entries.
That temporary map alone took about 35 ms. `shape.import-classify` took 38 ms,
almost exactly matching the concurrently rebuilt unwind table and making the
combined shape gate 39 ms.

The large-side intersection now marks the history's already-dense resolution
global indices in a temporary `Vec<bool>`, then scans the smaller DSO definition
surface and resolves only those names. It also skips the second history walk
when the intersection is empty and retains only relevant demand globals for
the later definition-event pass. This is the same set intersection and event
order with no new heuristic or semantic shortcut. On UV,
`shape.import-classify` falls from about 38.2 to 1.7 ms and the concurrently
limited shape gate from 39.1 to 20.0 ms; unwind collection becomes the new
barrier.

After a source-matched PGO retrain, 31 paired cold UV links measured
candidate/control **0.97873 (0.94698-0.99229)**, or **2.13% lower latency**.
The complete five-pair application screen linked 144/144 targets. Its 135
non-LTO applications improved in aggregate to **0.98225
(0.97074-0.99538)**; the nine full-LTO links were neutral at **0.99893
(0.98917-1.02035)**. Jujutsu was the screen's sole individual interval above
one, but a dedicated 31-pair rerun was neutral at **1.00613
(0.96600-1.03736)**. Its phase timings independently show the intended work
reduction (`shape.import-classify` 7.85 -> 1.09 ms), confirming the five-pair
signal was noise rather than the new representation regressing its path.

The exact source-matched PGO binary SHA-256 is
`b26fa67ed4901fba80ebc27a53d74d3ce14ae0893c96fbe228f0a06975feb743`;
the profile SHA-256 is
`e4890d4f21f2ab711c68654e258e199be63b75ea57d4de5edd08fbb07f4f625f`.
The one-worker instruction gate against round 371 passed all seven rows,
ranging from -0.44% to +0.70%. `scripts/test-all.sh --full` is green,
including 78 generated `--as-needed` semantic cases, native/AArch64/RISC-V/PE
differentials, all available fuzzers, the incremental soak, byte-identical
self-hosting, and the executable corpus. Mach-O execution and SDK-dependent
cases remain explicit Linux-host skips. The UV, full-corpus, Jujutsu follow-up,
and instruction-gate reports are durable under
`/home/user/reference/bald-captured-apps/reports/session-20260824`; the exact
binary is under `linkers/r372` in the same durable corpus root.


# Source history: b30a1475

```diff
commit b30a1475e3fe1a16d362e27252534a1914fc542f
Author: kevinheavey <24635973+kevinheavey@users.noreply.github.com>
Date:   Wed Aug 12 11:33:51 2026 +0200

    perf: accelerate giant Rust cold links

diff --git a/crates/bald-output/src/lib.rs b/crates/bald-output/src/lib.rs
index db59be20..8ef8c990 100644
--- a/crates/bald-output/src/lib.rs
+++ b/crates/bald-output/src/lib.rs
@@ -11,6 +11,8 @@ use memmap2::MmapMut;
 use rayon::prelude::*;
 use std::fs::OpenOptions;
 use std::os::unix::fs::OpenOptionsExt;
+#[cfg(target_os = "linux")]
+use std::os::unix::io::AsRawFd;
 use std::path::Path;
 
 use bald_elf::*;
@@ -233,6 +235,28 @@ pub fn write(
 
     file.set_len(total_size)?;
     mark("set_len");
+    #[cfg(target_os = "linux")]
+    if !reused
+        && total_size >= 128 << 20
+        && !std::env::var_os("BALD_FALLOCATE").is_some_and(|v| v == "0")
+    {
+        let t = std::time::Instant::now();
+        // Hundreds-of-MiB debug executables otherwise make every parallel
+        // mmap writer allocate extents through the page-fault path. On ext4
+        // those faults serialize on delayed-allocation locks (Mise spent over
+        // half its sampled cycles spinning there). Reserving the extent once
+        // costs about 1 ms and cuts 15-30 ms from 146-778 MB cold outputs.
+        // The older 50 MB corpus was 10% slower with fallocate, hence the
+        // conservative size gate. A reused inode already has its extents.
+        // Advisory: unsupported filesystems simply keep the old fault path.
+        let result = unsafe { libc::fallocate(file.as_raw_fd(), 0, 0, total_size as libc::off_t) };
+        if dbg {
+            eprintln!(
+                "write.fallocate: {:.3} ms rc={result}",
+                t.elapsed().as_secs_f64() * 1e3
+            );
+        }
+    }
     let mut map = unsafe { MmapMut::map_mut(&file) }
         .with_context(|| format!("cannot mmap output file {}", path.display()))?;
     mark("mmap");
@@ -605,77 +629,112 @@ pub fn write(
         // Entries with nothing to write are dropped while collecting, so the fan
         // out is over sections that actually copy bytes — a 2000-object link has
         // thousands of `.comment` inputs and one owner among them.
-        let merge_inputs: Vec<(&(u32, u32), &FragMap)> = layout
-            .merge_inputs
-            .iter()
-            .zip(layout.merge.iter())
-            .filter(|(_, fm)| {
-                // A compressed .debug_str/.debug_line_str section's bytes come
-                // from its prebuilt blob (below), not the merge fragments — skip
-                // it so the uncompressed strings don't overwrite the blob and
-                // overrun the now smaller section.
-                layout.outsecs[fm.outsec as usize].flags & SHF_COMPRESSED == 0
-                    && fm.owns_fragments()
-                    && fm.fragments().iter().any(|f| f.owned)
-            })
-            .collect();
-        let write_merge = |((file_idx, shndx), fm): &(&(u32, u32), &FragMap),
-                           split: bool|
-         -> Result<()> {
-            let osec = &layout.outsecs[fm.outsec as usize];
-            let data = files[*file_idx as usize].section_bytes(*shndx as usize)?;
-            let write_frags = |frags: &[bald_layout_types::MergeFrag]| {
-                for f in frags {
-                    if !f.owned {
-                        continue;
-                    }
-                    let dst = (osec.offset + f.out_off as u64) as usize;
-                    // SAFETY: fragment ranges are disjoint (one owner each) and
-                    // lie inside the output section, as in the section copy above.
+        if !layout.merge_writes.is_empty() {
+            // Large links retain the deduplicator's owner-only streams. Each
+            // group is one output section's contiguous content-shard range,
+            // so its writes are ordered and disjoint from every other group.
+            // This avoids rediscovering owners in millions of fragment-map
+            // records and replaces hash-scattered output faults with streams.
+            layout.merge_writes.par_iter().for_each(|group| {
+                let osec = &layout.outsecs[group.outsec as usize];
+                if osec.flags & SHF_COMPRESSED != 0 {
+                    return;
+                }
+                let base = osec.offset as usize;
+                for write in &group.writes {
+                    let dst = base + write.out_off as usize;
+                    // SAFETY: dedup assigns each owner a distinct range inside
+                    // its output section; groups partition those owners.
                     let dst = unsafe {
-                        std::slice::from_raw_parts_mut((out_base + dst) as *mut u8, f.len as usize)
+                        std::slice::from_raw_parts_mut(
+                            (out_base + dst) as *mut u8,
+                            write.len as usize,
+                        )
                     };
-                    copy_bytes(dst, &data[f.in_off as usize..(f.in_off + f.len) as usize]);
+                    copy_bytes(dst, write.bytes());
                 }
-            };
-            // A few Rust debug-string inputs contain a material fraction of all
-            // unique fragments. Split those tables so an otherwise-idle worker
-            // can steal their tail; most inputs stay one cheap outer-pool task.
-            const MERGE_CHUNK_FRAGS: usize = 512;
-            if split && fm.fragments().len() > MERGE_CHUNK_FRAGS * 2 {
-                fm.fragments()
-                    .par_chunks(MERGE_CHUNK_FRAGS)
-                    .for_each(write_frags);
-            } else {
-                write_frags(fm.fragments());
+            });
+            if dbg {
+                let writes: usize = layout.merge_writes.iter().map(|g| g.writes.len()).sum();
+                eprintln!(
+                    "  merge_streams: {} groups, {} unique runs",
+                    layout.merge_writes.len(),
+                    writes
+                );
             }
-            Ok(())
-        };
-        // Handing this to the pool costs a wake-up whether or not there is work
-        // to do, and a 2000-object C link has exactly one owned `.comment` to
-        // write — measurably slower parallel. Debug links have hundreds of
-        // thousands of fragments and want every core.
-        const MERGE_PAR_MIN_FRAGS: usize = 2048;
-        let frags: usize = merge_inputs
-            .iter()
-            .map(|(_, fm)| fm.fragments().len())
-            .sum();
-        if dbg {
-            eprintln!(
-                "  merge_inputs: {} entries (of {}), {} frags",
-                merge_inputs.len(),
-                layout.merge.len(),
-                frags
-            );
-        }
-        if frags < MERGE_PAR_MIN_FRAGS {
-            merge_inputs
-                .iter()
-                .try_for_each(|input| write_merge(input, false))?;
         } else {
-            merge_inputs
-                .par_iter()
-                .try_for_each(|input| write_merge(input, true))?;
+            let merge_inputs: Vec<(&(u32, u32), &FragMap)> = layout
+                .merge_inputs
+                .iter()
+                .zip(layout.merge.iter())
+                .filter(|(_, fm)| {
+                    // A compressed .debug_str/.debug_line_str section's bytes
+                    // come from its prebuilt blob (below), not the merge
+                    // fragments — skip it so uncompressed strings cannot
+                    // overwrite the blob.
+                    layout.outsecs[fm.outsec as usize].flags & SHF_COMPRESSED == 0
+                        && fm.owns_fragments()
+                        && fm.fragments().iter().any(|f| f.owned)
+                })
+                .collect();
+            let write_merge =
+                |((file_idx, shndx), fm): &(&(u32, u32), &FragMap), split: bool| -> Result<()> {
+                    let osec = &layout.outsecs[fm.outsec as usize];
+                    let data = files[*file_idx as usize].section_bytes(*shndx as usize)?;
+                    let write_frags = |frags: &[bald_layout_types::MergeFrag]| {
+                        for f in frags {
+                            if !f.owned {
+                                continue;
+                            }
+                            let dst = (osec.offset + f.out_off as u64) as usize;
+                            // SAFETY: fragment ranges are disjoint (one owner each)
+                            // and lie inside the output section.
+                            let dst = unsafe {
+                                std::slice::from_raw_parts_mut(
+                                    (out_base + dst) as *mut u8,
+                                    f.len as usize,
+                                )
+                            };
+                            copy_bytes(dst, &data[f.in_off as usize..(f.in_off + f.len) as usize]);
+                        }
+                    };
+                    // A few Rust debug-string inputs contain a material fraction
+                    // of all unique fragments. Split those tables so an idle
+                    // worker can steal their tail.
+                    const MERGE_CHUNK_FRAGS: usize = 512;
+                    if split && fm.fragments().len() > MERGE_CHUNK_FRAGS * 2 {
+                        fm.fragments()
+                            .par_chunks(MERGE_CHUNK_FRAGS)
+                            .for_each(write_frags);
+                    } else {
+                        write_frags(fm.fragments());
+                    }
+                    Ok(())
+                };
+            // Small links do not retain a write plan; parallel fan-out only
+            // pays once the fragment population is substantial.
+            const MERGE_PAR_MIN_FRAGS: usize = 2048;
+            let frags: usize = merge_inputs
+                .iter()
+                .map(|(_, fm)| fm.fragments().len())
+                .sum();
+            if dbg {
+                eprintln!(
+                    "  merge_inputs: {} entries (of {}), {} frags",
+                    merge_inputs.len(),
+                    layout.merge.len(),
+                    frags
+                );
+            }
+            if frags < MERGE_PAR_MIN_FRAGS {
+                merge_inputs
+                    .iter()
+                    .try_for_each(|input| write_merge(input, false))?;
+            } else {
+                merge_inputs
+                    .par_iter()
+                    .try_for_each(|input| write_merge(input, true))?;
+            }
         }
 
         if dbg {
@@ -839,7 +898,6 @@ pub fn write(
         && matches!(&layout.build_id, Some(bald_args::BuildId::Hash(_)))
         && rayon::current_num_threads() >= 8;
     let tail_chunk = (symtab_off as usize).div_ceil(DIGEST_CHUNK);
-
     // Metadata half, into `tail` (offsets shifted down by `symtab_off`).
     let tail_side = || {
         let tt0 = std::time::Instant::now();

```

# Source history: f041c5fb

```diff
commit f041c5fbc4b226c52d7c1cca699f54f199ef19c8
Author: kevinheavey <24635973+kevinheavey@users.noreply.github.com>
Date:   Wed Sep 2 00:08:13 2026 +0200

    perf: apply Reld lessons to linking and benchmarks
    
    Hash per-file exotic sections, split very large output copies, and add the custom-section workload. Keep linker comparisons cold-only and build Reld with equivalent PGO treatment.

diff --git a/crates/bald-output-io/src/lib.rs b/crates/bald-output-io/src/lib.rs
index 6fbf9c47..2b962767 100644
--- a/crates/bald-output-io/src/lib.rs
+++ b/crates/bald-output-io/src/lib.rs
@@ -397,6 +397,16 @@ impl LayoutPrepopulate {
             return Ok(None);
         };
         let cleanup = || remove_if_same_file(path, identity);
+        // tmpfs fallocate eagerly allocates and zeroes memory. On a captured
+        // 28 MiB Rust link, reserving the 48 MiB estimate took 26 ms before
+        // useful output work could begin; late mmap faults were cheaper. Disk
+        // filesystems can still turn the reservation into cheap unwritten
+        // extents, so retain the measured prepopulation route everywhere else.
+        #[cfg(target_os = "linux")]
+        if !prepopulate_supported_on_file_system(&file) {
+            cleanup();
+            return Ok(None);
+        }
         #[cfg(target_os = "linux")]
         if !reserve {
             let mut stat = std::mem::MaybeUninit::<libc::statvfs>::uninit();
@@ -510,6 +520,24 @@ impl LayoutPrepopulate {
     }
 }
 
+#[cfg(target_os = "linux")]
+const TMPFS_MAGIC: u64 = 0x0102_1994;
+
+#[cfg(target_os = "linux")]
+fn prepopulate_supported_for_type(file_system_type: u64) -> bool {
+    file_system_type != TMPFS_MAGIC
+}
+
+#[cfg(target_os = "linux")]
+fn prepopulate_supported_on_file_system(file: &std::fs::File) -> bool {
+    let mut information = std::mem::MaybeUninit::<libc::statfs>::uninit();
+    let result = unsafe { libc::fstatfs(file.as_raw_fd(), information.as_mut_ptr()) };
+    // Preserve the established path when the kernel cannot identify the
+    // filesystem. The targeted regression is specifically known tmpfs.
+    result != 0
+        || prepopulate_supported_for_type(unsafe { information.assume_init() }.f_type as u64)
+}
+
 impl Drop for LayoutPrepopulate {
     fn drop(&mut self) {
         self.stop.store(true, std::sync::atomic::Ordering::Relaxed);
@@ -693,6 +721,18 @@ fn system_page_size() -> usize {
     unsafe { libc::sysconf(libc::_SC_PAGESIZE) }.max(1) as usize
 }
 
+#[cfg(all(test, target_os = "linux"))]
+mod tests {
+    use super::*;
+
+    #[test]
+    fn speculative_prepopulation_skips_tmpfs() {
+        assert!(!prepopulate_supported_for_type(TMPFS_MAGIC));
+        assert!(prepopulate_supported_for_type(0xef53)); // ext2/3/4
+        assert!(prepopulate_supported_for_type(0x5846_5342)); // XFS
+    }
+}
+
 #[cfg(windows)]
 fn system_page_size() -> usize {
     use windows_sys::Win32::System::SystemInformation::{GetSystemInfo, SYSTEM_INFO};

```

# Source history: fb55ba87

```diff
commit fb55ba87a3449a395542a10c5807f52e55a99018
Author: kevinheavey <24635973+kevinheavey@users.noreply.github.com>
Date:   Fri Sep 18 22:17:34 2026 +0200

    Collapse ELF branch chains while preserving binding and relocation records

diff --git a/crates/bald-args-state/src/lib.rs b/crates/bald-args-state/src/lib.rs
index fdfde7bb..cd968ae4 100644
--- a/crates/bald-args-state/src/lib.rs
+++ b/crates/bald-args-state/src/lib.rs
@@ -239,6 +239,7 @@ pub struct OptimizationState {
     pub unique_orphans: bool,
     pub relax: bool,
     pub relax_gp: bool,
+    pub branch_to_branch: bool,
     pub remap_inputs: Vec<(String, String)>,
     pub android_relr_tags: bool,
     pub memtag_mode: Option<MemtagMode>,
@@ -403,6 +404,7 @@ impl Default for OptimizationState {
             unique_orphans: false,
             relax: true,
             relax_gp: true,
+            branch_to_branch: true,
             remap_inputs: Vec::new(),
             android_relr_tags: false,
             memtag_mode: None,
diff --git a/crates/bald-branch-chain/src/lib.rs b/crates/bald-branch-chain/src/lib.rs
new file mode 100644
index 00000000..4bd3a4c9
--- /dev/null
+++ b/crates/bald-branch-chain/src/lib.rs
@@ -0,0 +1,167 @@
+//! Collapse relocated unconditional branch chains without moving instructions.
+mod retained;
+
+use anyhow::Result;
+use bald_elf::{Arch, R_AARCH64_JUMP26, R_X86_64_PC32, R_X86_64_PLT32, SHF_EXECINSTR, SHF_WRITE};
+use bald_input_types::{FileRef, InputSectionId, InputSymbolId, SymbolId};
+use bald_output_apply_types::RelocationLayout;
+use bald_resolve_types::Resolution;
+use rustc_hash::{FxHashMap, FxHashSet};
+
+/// Edges use final virtual addresses, including PLT routing. Consequently an
+/// interposable reference cannot accidentally match its local implementation.
+/// Only immutable executable bytes with an explicit jump relocation are edges;
+/// data references, unrelocated bytes, calls, and writable code are not decoded.
+pub fn collect(
+    files: &[FileRef],
+    resolution: &Resolution,
+    layout: &RelocationLayout<'_, '_>,
+) -> Result<FxHashMap<u64, u64>> {
+    if !matches!(layout.arch, Arch::X86_64 | Arch::Aarch64) {
+        return Ok(FxHashMap::default());
+    }
+    let mut edges = FxHashMap::default();
+    for (fi, file) in files.iter().enumerate() {
+        for (si, section) in file.sections.iter().enumerate() {
+            if section.sh_flags & (SHF_EXECINSTR | SHF_WRITE) != SHF_EXECINSTR {
+                continue;
+            }
+            let placement = &layout.placements[fi][si];
+            let Some(output) = placement.out_sec.output_section() else {
+                continue;
+            };
+            if layout.outsecs[output.index()].flags & SHF_WRITE != 0 {
+                continue;
+            }
+            let base = layout.outsecs[output.index()].addr + placement.offset;
+            let bytes = file.section_bytes(si)?;
+            for rela in file.relas_for(si)? {
+                let off = rela.r_offset as usize;
+                let start = match layout.arch {
+                    Arch::X86_64
+                        if matches!(rela.rtype(), R_X86_64_PC32 | R_X86_64_PLT32)
+                            && off > 0
+                            && bytes.get(off - 1) == Some(&0xe9)
+                            && bytes.get(off..off.saturating_add(4)).is_some() =>
+                    {
+                        off - 1
+                    }
+                    Arch::Aarch64
+                        if rela.rtype() == R_AARCH64_JUMP26
+                            && bytes.get(off..off.saturating_add(4)).is_some_and(|b| {
+                                u32::from_le_bytes(b.try_into().unwrap()) & 0xfc00_0000
+                                    == 0x1400_0000
+                            }) =>
+                    {
+                        off
+                    }
+                    _ => continue,
+                };
+                let Some((target, addend)) = target(
+                    files,
+                    resolution,
+                    layout,
+                    fi,
+                    rela.sym() as usize,
+                    rela.r_addend,
+                ) else {
+                    continue;
+                };
+                let bias = if layout.arch == Arch::X86_64 { 4 } else { 0 };
+                edges.insert(
+                    base + start as u64,
+                    target.wrapping_add_signed(addend).wrapping_add(bias),
+                );
+            }
+        }
+    }
+    Ok(collapse(edges))
+}
+
+pub fn optimize(
+    files: &[FileRef],
+    resolution: &Resolution,
+    layout: &mut bald_layout_types::Layout,
+) -> Result<()> {
+    layout.relocations.branch_routes =
+        collect(files, resolution, &RelocationLayout::from_layout(layout))?;
+    retained::rewrite(files, resolution, layout)
+}
+
+fn target(
+    files: &[FileRef],
+    resolution: &Resolution,
+    layout: &RelocationLayout<'_, '_>,
+    fi: usize,
+    sym: usize,
+    mut addend: i64,
+) -> Option<(u64, i64)> {
+    let file = &files[fi];
+    let mut target = layout.values[fi].get(sym)?.get()?;
+    if let Some(dynamic) = layout.dynamic.as_ref().filter(|d| d.shared) {
+        let id = InputSymbolId::new(
+            InputSectionId::from_usize_unchecked(fi, 0).file(),
+            SymbolId::from_usize_unchecked(sym),
+        );
+        if let Some(global) =
+            bald_reloc::interposable_gidx(file, resolution, dynamic.preemptible, id)
+            && let Some(plt) = dynamic.plt_addr(layout.outsecs, global)
+        {
+            target = plt;
+            if layout.arch == Arch::Aarch64 {
+                addend = 0;
+            }
+        }
+    }
+    Some((target, addend))
+}
+
+/// Linear graph walk with path compression. Cycles and paths entering cycles
+/// are retained, with no arbitrary chain-length cap and no recursive stack.
+fn collapse(edges: FxHashMap<u64, u64>) -> FxHashMap<u64, u64> {
+    let mut resolved = FxHashMap::<u64, Option<u64>>::default();
+    let mut path = Vec::new();
+    let mut visiting = FxHashSet::default();
+    for &start in edges.keys() {
+        if resolved.contains_key(&start) {
+            continue;
+        }
+        path.clear();
+        visiting.clear();
+        let mut cursor = start;
+        let destination = loop {
+            if let Some(&done) = resolved.get(&cursor) {
+                break done;
+            }
+            let Some(&next) = edges.get(&cursor) else {
+                break Some(cursor);
+            };
+            if !visiting.insert(cursor) {
+                break None;
+            }
+            path.push(cursor);
+            cursor = next;
+        };
+        for &node in &path {
+            resolved.insert(node, destination);
+        }
+    }
+    resolved
+        .into_iter()
+        .filter_map(|(from, to)| to.map(|to| (from, to)))
+        .collect()
+}
+
+#[cfg(test)]
+mod tests {
+    use super::*;
+
+    #[test]
+    fn long_chains_and_cycles() {
+        let mut edges: FxHashMap<_, _> = (0..100_000).map(|i| (i, i + 1)).collect();
+        edges.extend([(200_000, 200_001), (200_001, 200_000), (200_002, 200_000)]);
+        let result = collapse(edges);
+        assert_eq!(result.len(), 100_000);
+        assert!(result.values().all(|&value| value == 100_000));
+    }
+}
diff --git a/crates/bald-layout/src/lib.rs b/crates/bald-layout/src/lib.rs
index 848d65ef..c978675b 100644
--- a/crates/bald-layout/src/lib.rs
+++ b/crates/bald-layout/src/lib.rs
@@ -285,7 +285,16 @@ pub fn compute<'link>(
     resolution: &mut Resolution<'link>,
     pre: Option<bald_layout_bin_types::PreLayout<'link>>,
 ) -> bald_error::Result<Layout<'link>> {
-    compute_impl(diagnostics, cache, inputs, resolution, pre).with_kind(ErrorKind::MalformedInput)
+    let branch_to_branch =
+        inputs.options.target.branch_to_branch && !inputs.options.image.relocatable;
+    let files = inputs.files;
+    let mut layout = compute_impl(diagnostics, cache, inputs, resolution, pre)
+        .with_kind(ErrorKind::MalformedInput)?;
+    if branch_to_branch {
+        bald_branch_chain::optimize(files, resolution, &mut layout)
+            .with_kind(ErrorKind::MalformedInput)?;
+    }
+    Ok(layout)
 }
 
 fn compute_impl<'link>(

```
