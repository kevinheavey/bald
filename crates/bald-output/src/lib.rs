use anyhow::{Context as _, Result};
use bald_arithmetic::align_up_pow2 as align_up;
use bald_error::ResultExt as _;
use bald_error_core::ErrorKind;
use bald_input_cache_io::output_digest::needed;
use bald_input_cache_state as cache;
use bald_input_storage::LinkStorage;
use bald_input_types::FileRef;
use bald_layout_merge_types::MergeWritePlan;
use bald_layout_placement::{ehdr_size, phdr_size, sym_size};
use bald_layout_types::Layout;
use bald_output_apply_eh::write_eh_frame;
use bald_output_apply_types::{Job, JobGap, JobSpan};
use bald_output_build::DebugBlob;
use bald_output_build::symbol_metadata::{SymbolMetadata, symbol_metadata};
use bald_output_digest::{DIGEST_CHUNK, DigestPartial, digest_chunk_partial};
use bald_output_dyn::DynamicInputs;
use bald_output_eh_record::EhLayout;
use bald_output_image_edits::ImageEdits;
use bald_output_io::OutputTransaction;
use bald_output_policy::output::{PRODUCTION as OUTPUT_POLICY, StreamingWriteRoute};
use bald_output_prepare::{
    MapRequest, MappedOutput, OpenPlan, OpenPlanRequest, map_output, open_and_plan, retained_merge_output_bytes,
    section_file_bytes,
};
use bald_output_prepopulate::LayoutPrepopulate;
use bald_output_program_headers::write_elf_headers;
use bald_output_unmap::digest_mapped_prefix;
use bald_parallel_write::image::ImageMut;
use bald_resolve_types::Resolution;
use rayon::prelude::*;
use std::path::Path;

#[inline]
fn streaming_route(
    prepared_output: bool,
    file_data_end: u64,
    retained_merge_bytes: u64,
) -> Option<StreamingWriteRoute> {
    cfg!(target_os = "linux")
        .then(|| OUTPUT_POLICY.streaming_write(prepared_output, file_data_end, retained_merge_bytes))
        .flatten()
}

/// Whether the finished layout has enough output-ordered copy and merge work
/// to repay a dedicated streaming write pool.
pub fn streaming_write_workers(
    file_data_end: u64,
    merge_writes: &MergeWritePlan<'_>,
    prepared_output: bool,
) -> Option<usize> {
    streaming_route(prepared_output, file_data_end, retained_merge_output_bytes(merge_writes.groups()))
        // Streaming copy is memory-bound; keep its pool within the link's
        // selected worker budget rather than reintroducing SMT oversubscription.
        .map(|route| route.workers.min(rayon::current_num_threads()))
}

/// Inputs for materializing a completed ELF layout.
pub struct WriteRequest<'a, 'link> {
    pub report_errors: (&'a bald_args_diagnostics::Diagnostics, Option<bool>),
    pub storage: &'link LinkStorage,
    pub output_transaction: &'a OutputTransaction,
    pub cache: cache::CacheRecorder<'link>,
    pub path: &'a Path,
    pub files: &'a [FileRef<'link>],
    pub resolution: &'a Resolution<'link>,
    pub layout: &'a Layout<'link>,
    pub strip_all: bool,
    pub image_edits: ImageEdits,
    /// `--[no-]apply-dynamic-relocs`: whether a RELA dynamic relocation's
    /// place also holds the value the loader will put there.
    pub apply_dynamic_relocs: bool,
    pub dynamic_linker: &'a str,
    /// Pre-compressed `.debug_*` section blobs (Chdr + zlib stream), keyed by
    /// output-section index. Empty unless --compress-debug-sections=zlib. The
    /// matching sections carry SHF_COMPRESSED in `layout` (sized to the blob),
    /// and `build_jobs` skips them, so nothing else writes those bytes.
    pub debug_blobs: &'a [DebugBlob],
    pub prepared_output: Option<LayoutPrepopulate>,
    /// The debug file to split off afterwards. If it can take the image's
    /// end as it is written, the finished mapping is retained for the split.
    pub debug_file: Option<&'a bald_output_split_map::Request<'a>>,
    /// A post-link step rewrites the ELF tail and sets the final length.
    pub tail_follows: bool,
    /// Receives a hashed build ID's state when a post-link step follows.
    pub retained_build_id: Option<&'a bald_par::Once<bald_output_patch::RetainedBuildId>>,
    /// Nothing rewrites the output after this (no raw `--oformat` image, no
    /// debug post-processing), so the cache may take its digest from the
    /// bytes written here where it needs one.
    pub final_bytes: bool,
    /// Leave the output open for the exiting process to close, after the
    /// fork parent is released: macOS writes back the mapping's dirty pages
    /// when the descriptor closes.
    pub defer_close: bool,
    /// Nothing executes the output and the exiting process joins teardown (not on macOS: write-back moves its mtime).
    pub teardown_after_release: bool,
}

struct ParallelWriteInputs<'a, 'link> {
    report_errors: (&'a bald_args_diagnostics::Diagnostics, Option<bool>),
    reuse: Option<&'a bald_elf_reuse::Reuse>,
    cache: cache::CacheRecorder<'link>,
    files: &'a [FileRef<'link>],
    resolution: &'a Resolution<'link>,
    layout: &'a Layout<'link>,
    interp_path: &'a str,
    image_edits: ImageEdits,
    apply_dynamic_relocs: bool,
}

struct ContentWritePlan<'a> {
    jobs: &'a [Job],
    spans: &'a [JobSpan],
    job_gaps: &'a [JobGap],
    debug_blobs: &'a [DebugBlob],
}

struct TailWritePlan<'a, 'link> {
    symbols: bald_output_tail::SymbolTablePlan<'a, 'link>,
    sections: bald_output_section_headers::SectionHeaderPlan<'a>,
    shnum: u64,
}

#[derive(Clone, Copy)]
struct ParallelWriteMode {
    compare_reused: bool,
    preserved_unwind: bool,
    reused: bool,
    prepared_covers_output: bool,
    retained_merge_bytes: u64,
    /// Set when the output is written in output order by a streaming pool;
    /// its chunk size and the giant-output choice exist only then.
    streaming: Option<StreamingWriteRoute>,
}

impl ParallelWriteMode {
    fn streaming_write(self) -> bool {
        self.streaming.is_some()
    }

    fn giant_write(self) -> bool {
        self.streaming.is_some_and(|route| route.giant)
    }
}

struct ParallelWriteRequest<'a, 'link> {
    out: &'a mut [u8],
    pages: bald_output_unmap::pages::FilePages<'a>,
    inputs: ParallelWriteInputs<'a, 'link>,
    content: ContentWritePlan<'a>,
    tail: TailWritePlan<'a, 'link>,
    mode: ParallelWriteMode,
}

struct ParallelWriteResult {
    discarded_content: bool,
    content_partials: Option<Vec<DigestPartial>>,
    tail_partials: Option<Vec<DigestPartial>>,
    boundary_chunk: usize,
    tail_chunk: usize,
    hash_id: bool,
    rooms: Vec<(u64, u64)>,
}

/// A chunk's digest, taken early; `bald_output_content_gate::EarlyDigest` names the type.
type EarlyPartial = bald_par::Mutex<Option<DigestPartial>>;

fn write_parallel(par: &bald_par::Par, request: ParallelWriteRequest<'_, '_>) -> Result<ParallelWriteResult> {
    let ParallelWriteRequest {
        out,
        pages,
        inputs:
            ParallelWriteInputs {
                report_errors,
                reuse,
                cache,
                files,
                resolution,
                layout,
                interp_path,
                image_edits,
                apply_dynamic_relocs,
            },
        content: content_plan,
        tail: tail_plan,
        mode,
    } = request;
    let compare_reused = mode.compare_reused;
    let serial = rayon::current_num_threads() == 1;
    let symtab_off = tail_plan.symbols.symtab_off;
    let shoff = tail_plan.sections.shoff();
    let shnum = tail_plan.shnum;
    let (content, tail) = out.split_at_mut(symtab_off as usize);
    let boundary_chunk = symtab_off as usize / DIGEST_CHUNK;
    let hash_id = layout.dynamic.info.as_ref().is_none_or(|d| d.layout.android_reloc_count == 0)
        && boundary_chunk > 1
        && layout.metadata.build_id.as_ref().is_some_and(|metadata| {
            metadata.value.hash_len().is_some_and(|len| len <= bald_layout_types::BUILD_ID_LEN)
                && !layout.sections.outsecs[metadata.section].is_nobits()
        })
        && rayon::current_num_threads() >= 8
        && !layout.target.arch.big_endian();
    let tail_chunk = (symtab_off as usize).div_ceil(DIGEST_CHUNK);
    // Image edits change bytes after the copy, so those bytes digest
    // afterwards. Code is digested last anyway: an edit of code alone keeps
    // the streaming digest of everything else.
    let auth_edits = layout
        .dynamic
        .info
        .as_ref()
        .and_then(|d| d.layout.auth_relr.as_ref())
        .is_some_and(|state| state.section.is_some());
    // Memory-tag patching rewrites chunks after the copy. A REL target's
    // dynamic addends are stored into copied bytes after it too
    // (`RelAddends::apply`), but only their chunks are hashed again: hashing
    // after the copy cost CMake's i386 debug link 12 ms (6%) of rereading.
    let memtag = layout.dynamic.info.as_ref().is_some_and(|info| info.layout.memtag_globals.is_some());
    let early_hashable = hash_id && !image_edits.outside_code() && !auth_edits && !memtag;
    let early_digest_discard = early_hashable && mode.streaming_write();
    // A reused output's copy, whose jobs also clear the gaps between them,
    // hashes each chunk as its last writer finishes too, while its bytes are
    // still in cache; a separate pass reread all of ruff's 157 MB image. It
    // keeps the pages: dropping them beside the copy contends on the file's
    // dirty-page lock.
    let early_digest = early_digest_discard || (early_hashable && mode.reused && !compare_reused);
    // An `--incremental` link's room after its debug sections is a hole.
    let rooms = if layout.image.incremental.enabled() {
        bald_layout_unloaded::rooms(&layout.sections.outsecs, &layout.sections.order, symtab_off)
    } else {
        Vec::new()
    };
    if let Some(digests) = cache::output_digests(cache.read()).filter(|_| !rooms.is_empty()) {
        digests.record_unwritten(rooms.clone());
    }
    let zero_chunks = bald_output_digest::whole_chunks(&rooms, boundary_chunk);
    let early_partials: Vec<EarlyPartial> =
        if early_digest { (0..boundary_chunk).map(|_| EarlyPartial::new(None)).collect() } else { Vec::new() };

    let dyn_side = |par: &bald_par::Par, out: &mut ImageMut<'_>| {
        let mut thunk_targets = Vec::new();
        if layout.target.arch.is_aarch64()
            && layout
                .dynamic
                .info
                .as_ref()
                .is_some_and(|d| d.metadata.lld && d.layout.plt.entries().is_some_and(|p| p.ibt))
        {
            thunk_targets.extend(layout.relocations.veneers.iter().map(|v| v.target));
            thunk_targets.sort_unstable();
            thunk_targets.dedup();
        }
        bald_output_dyn::ordered::write(
            par,
            cache,
            out,
            files,
            resolution,
            DynamicInputs {
                compare_reused,
                thunk_targets: &thunk_targets,
                cet: reuse
                    .filter(|_| image_edits.rewrite_endbr && layout.image.incremental.uses_slots())
                    .map(|reuse| reuse.session.as_ref()),
                layout,
            },
            interp_path,
        )
    };
    let eh_side = |par: &bald_par::Par, out: &mut ImageMut<'_>| {
        write_eh_frame(par, cache, mode.preserved_unwind, out, files, EhLayout::new(layout, resolution))
    };
    let content_side = |par: &bald_par::Par, out: &mut ImageMut<'_>| {
        bald_output_content::write_content(
            par,
            bald_output_content::ContentRequest {
                copy: bald_output_content::CopyRequest {
                    inputs: bald_output_content::CopyInputs {
                        record_a53: image_edits.record_a53,
                        slots: layout.image.incremental.uses_slots(),
                        reuse,
                        cache,
                        files,
                        resolution,
                        layout: bald_output_content::ContentLayout::from_layout(layout, files, apply_dynamic_relocs)
                            .with_error_reports(report_errors),
                    },
                    plan: bald_output_content::CopyPlan {
                        jobs: content_plan.jobs,
                        spans: content_plan.spans,
                        job_gaps: content_plan.job_gaps,
                        ordered_chunk_bytes: mode.streaming.map(|route| route.ordered_chunk_bytes),
                    },
                    mode: bald_output_content::CopyMode {
                        compare_reused,
                        reused: mode.reused,
                        prepared_covers_output: mode.prepared_covers_output,
                        retained_merge_bytes: mode.retained_merge_bytes,
                    },
                    early_digest: early_digest.then_some(bald_output_content_gate::EarlyDigest {
                        boundary_chunk,
                        early_partials: &early_partials,
                        drop_pages: early_digest_discard.then_some(pages),
                    }),
                },
                debug_blobs: content_plan.debug_blobs,
            },
            out,
        )
    };
    // Only concurrent section writers need to share the prefix. Once they
    // join, the caller can use its original slice for addends and patches.
    let write_sections = |par: &bald_par::Par, content: &mut [u8]| {
        // Static links can still emit interpreter bytes and IFUNC relocations.
        let dynamic = layout.dynamic.info.is_some()
            || layout.synthetic.ifunc_sections.is_some()
            || layout.synthetic.interp_phdr.is_some();
        let unwind = layout.synthetic.eh_sec.is_some();
        if !dynamic && !unwind {
            return (content_side(par, &mut ImageMut::new(content)), Ok(Default::default()));
        }
        let (copied, (addends, eh)) = if serial {
            bald_join::serial_with(
                &mut ImageMut::new(content),
                |out| content_side(par, out),
                |out| bald_join::serial_with(out, |out| dyn_side(par, out), |out| eh_side(par, out)),
            )
        } else {
            // Keep the unwind tables alongside the copy (ClickHouse: 17 ms
            // with nothing beside them if written afterwards).
            let view = bald_parallel_write::SharedMut::new(content);
            let write_dynamic = |par: &bald_par::Par| {
                // SAFETY: this arm accesses only synthetic dynamic sections.
                // REL addends that may land in .eh_frame wait for the join.
                dyn_side(par, &mut unsafe { ImageMut::from_shared(view) })
            };
            let write_unwind = |par: &bald_par::Par| {
                // SAFETY: this arm accesses only its .eh_frame records and
                // .eh_frame_hdr rows.
                eh_side(par, &mut unsafe { ImageMut::from_shared(view) })
            };
            par.join(
                |par| {
                    // SAFETY: this arm accesses input content, its padding
                    // and the synthetic sections the other arms leave to it.
                    content_side(par, &mut unsafe { ImageMut::from_shared(view) })
                },
                |par| {
                    if !dynamic {
                        (Ok(Default::default()), write_unwind(par))
                    } else if !unwind {
                        (write_dynamic(par), Ok(()))
                    } else {
                        par.join(write_dynamic, write_unwind)
                    }
                },
            )
        };
        (copied, addends.and_then(|addends| eh.map(|()| addends)))
    };
    let tail_side = |par: &bald_par::Par| {
        bald_output_tail::write_tail(
            par,
            bald_output_tail::TailRequest {
                pages: Some(pages),
                layout: bald_output_section_headers::TailLayout {
                    plt_relocations: layout.dynamic.info.as_ref().filter(|_| layout.target.lld).and_then(|dynamic| {
                        let plt = dynamic.layout.plt.entries()?;
                        Some((dynamic.layout.rela_plt_sec?, plt.got))
                    }),
                    dynamic_tables: layout
                        .dynamic
                        .info
                        .as_ref()
                        .filter(|_| layout.target.lld)
                        .map(|dynamic| (dynamic.layout.dynsym_sec, dynamic.layout.dynstr_sec)),
                    arch: layout.target.arch,
                    lld: layout.target.lld,
                    outsecs: &layout.sections.outsecs,
                    order: &layout.sections.order,
                    emit_relocs: &layout.relocations.emit_relocs,
                    link_order_targets: &layout.sections.link_order_targets,
                    verneed_count: layout.dynamic.info.as_ref().map_or(0, |dynamic| dynamic.metadata.verneeds.len()),
                    verdef_count: layout.dynamic.info.as_ref().map_or(0, |dynamic| dynamic.metadata.verdefs.len()),
                },
                symbols: tail_plan.symbols,
                sections: tail_plan.sections,
                mode: bald_output_tail::TailMode {
                    compare_reused,
                    hash_id,
                    tail_chunk,
                    streaming_write: mode.streaming_write(),
                    giant_write: mode.giant_write(),
                    prepared_covers_output: mode.prepared_covers_output,
                },
            },
            tail,
        )
    };
    let ((content_res, dyn_eh_res, content_partials), tail_partials) = {
        bald_join::join(
            par,
            serial,
            |par| {
                // What the image edits learn from the inputs overlaps the copy.
                let ((mut content_res, dyn_eh_res), prepared) = if image_edits.any() {
                    bald_join::join(
                        par,
                        serial,
                        |par| write_sections(par, content),
                        |par| Some(image_edits.prepare(par, files, resolution, layout, reuse.is_some())),
                    )
                } else {
                    (write_sections(par, content), None)
                };
                // REL addends go in places the copy and GOT writers also fill:
                // store them now, after both, so one write lands last.
                let dyn_eh_res = dyn_eh_res.map(|addends| {
                    addends.apply_noting(&mut ImageMut::new(content), layout.target.arch, |at| {
                        for chunk in at / DIGEST_CHUNK..=(at + 3) / DIGEST_CHUNK {
                            if let Some(partial) = early_partials.get(chunk) {
                                partial.with(|partial| *partial = None);
                            }
                        }
                    })
                });
                if auth_edits && content_res.is_ok() && dyn_eh_res.is_ok() {
                    content_res = bald_pauth_relr::patch_and_write(content, files, resolution, layout);
                }
                if content_res.is_ok()
                    && dyn_eh_res.is_ok()
                    && layout.dynamic.info.as_ref().is_some_and(|info| info.layout.memtag_globals.is_some())
                {
                    content_res = bald_reloc::memtag::patch(content, files, resolution, layout);
                }
                if let Some(prepared) = prepared.as_ref()
                    && content_res.is_ok()
                    && dyn_eh_res.is_ok()
                {
                    content_res = image_edits.apply(
                        par,
                        content,
                        files,
                        resolution,
                        layout,
                        prepared,
                        (cache, reuse.map(|reuse| reuse.session.as_ref())),
                    );
                    let redo = image_edits.redigest(layout).filter(|_| early_digest);
                    for chunk in redo.map_or(0..0, |r| r.start / DIGEST_CHUNK..r.end.div_ceil(DIGEST_CHUNK)) {
                        if let Some(partial) = early_partials.get(chunk) {
                            partial.with(|partial| *partial = None);
                        }
                    }
                }
                if content_res.is_ok() && dyn_eh_res.is_ok() {
                    content_res = bald_output_synthetic::write_auxiliary_remapped(
                        par,
                        content,
                        layout.target.arch,
                        &layout.sections.outsecs,
                        &layout.relocations.emit_relocs,
                        &layout.script.script_writes,
                        prepared.as_ref().map(|p| &p.arm_relocation_offsets),
                        (!layout.script.script_writes.is_empty()
                            && (!layout.relocations.veneers.is_empty()
                                || !layout.relocations.erratum_patches.is_empty()))
                        .then(|| bald_output_synthetic::VeneerLayout::of(layout)),
                    );
                }
                if content_res.is_ok() && dyn_eh_res.is_ok() {
                    image_edits.record_state((cache, reuse.map(|reuse| reuse.session.as_ref())));
                }
                if hash_id
                    && content_res.is_ok()
                    && let Err(error) =
                        write_elf_headers(par, content, bald_output_header_layout::of(layout), shoff, shnum)
                {
                    content_res = Err(error);
                }
                let partials = (hash_id && content_res.is_ok() && dyn_eh_res.is_ok()).then(|| {
                    if early_digest {
                        // Hash only the chunks the copy left, one task each:
                        // they lie together (code, the debug sections' ends),
                        // and split by count over every chunk they fell to a
                        // few workers for ~1.3 ms of ruff's link.
                        let missing: Vec<usize> = (0..boundary_chunk)
                            .filter(|&chunk| early_partials[chunk].with(|partial| partial.is_none()))
                            .collect();
                        let hashed: Vec<_> = par
                            .iter(&missing)
                            .with_max_len(1)
                            .map(|&chunk| {
                                if zero_chunks.binary_search(&chunk).is_ok() {
                                    return bald_output_digest::digest_zero_chunk(chunk);
                                }
                                let start = chunk * DIGEST_CHUNK;
                                let bytes = &content[start..start + DIGEST_CHUNK];
                                let partial = digest_chunk_partial(chunk, bytes);
                                // Only a streaming write drops its pages here.
                                #[cfg(target_os = "linux")]
                                if early_digest_discard {
                                    pages.discard(bytes);
                                }
                                partial
                            })
                            .collect();
                        let mut hashed = hashed.into_iter();
                        (0..boundary_chunk)
                            .map(|chunk| early_partials[chunk].with(Option::take).or_else(|| hashed.next()))
                            .collect::<Option<Vec<_>>>()
                            .expect("every chunk is digested")
                    } else {
                        digest_mapped_prefix(
                            par,
                            content,
                            boundary_chunk,
                            compare_reused.then_some(pages),
                            &zero_chunks,
                        )
                    }
                });
                (content_res, dyn_eh_res, partials)
            },
            tail_side,
        )
    };
    content_res?;
    dyn_eh_res?;
    let tail_partials = tail_partials?;
    Ok(ParallelWriteResult {
        discarded_content: hash_id && compare_reused && !early_digest_discard,
        content_partials,
        tail_partials,
        boundary_chunk,
        tail_chunk,
        hash_id,
        rooms,
    })
}

pub fn write_reusing(
    par: &bald_par::Par,
    request: WriteRequest<'_, '_>,
    reuse: Option<&bald_elf_reuse::Reuse>,
) -> bald_error_core::Result<Option<bald_output_unmap::PendingUnmap>> {
    write_retaining(par, request, reuse, None)
}

/// Keep the completed mapping alive for a requested output conversion.
pub fn write_retaining(
    par: &bald_par::Par,
    request: WriteRequest<'_, '_>,
    reuse: Option<&bald_elf_reuse::Reuse>,
    image: Option<&bald_par::Once<bald_output_unmap::FinishedImage>>,
) -> bald_error_core::Result<Option<bald_output_unmap::PendingUnmap>> {
    write_inner(par, request, reuse, image).with_kind(ErrorKind::InternalInvariant)
}

fn write_inner(
    par: &bald_par::Par,
    request: WriteRequest<'_, '_>,
    reuse: Option<&bald_elf_reuse::Reuse>,
    image: Option<&bald_par::Once<bald_output_unmap::FinishedImage>>,
) -> Result<Option<bald_output_unmap::PendingUnmap>> {
    let WriteRequest {
        report_errors,
        output_transaction,
        storage,
        cache,
        path,
        files,
        resolution,
        layout,
        strip_all: strip,
        image_edits,
        apply_dynamic_relocs,
        dynamic_linker: interp_path,
        debug_blobs,
        prepared_output,
        debug_file,
        tail_follows,
        retained_build_id,
        final_bytes,
        defer_close,
        teardown_after_release,
    } = request;
    let retained_merge_bytes = retained_merge_output_bytes(layout.sections.merge_writes.groups());
    let route = streaming_route(
        prepared_output.as_ref().is_some_and(LayoutPrepopulate::streaming_supported),
        layout.image.file_data_end,
        retained_merge_bytes,
    );
    let streaming_write = route.is_some();
    // `-s` drops the static symbol tables' headers too, as GNU ld and lld
    // do, unless --emit-relocs sections still link to `.symtab`.
    let symbol_tables = !strip || !layout.relocations.emit_relocs.is_empty();
    let section_names =
        bald_output_section_headers::section_names(&layout.sections.outsecs, &layout.sections.order, symbol_tables);

    let local_chunks = &layout.symbols.symtab.local_chunks;
    let (global_syms, local_globals) = layout.symbols.symtab.globals();

    // Independent startup jobs share one join: the small name-byte reduction
    // over layout's already-gathered symbols and output-file open/rename-aside.
    // A reused inode also builds its ordered copy jobs here (gap restoration
    // needs them before mmap writers); a fresh inode defers the scan into
    // copy+relocate below.
    // Only set_len/mmap need the symbol sizes, so they wait below.
    let tiny_metadata = local_chunks.len() <= 16
        && global_syms.len() <= 16
        && local_chunks
            .iter()
            .try_fold(global_syms.len(), |count, chunk| count.checked_add(chunk.len()).filter(|&count| count <= 16))
            .is_some();
    let metadata_job = |par: &bald_par::Par| symbol_metadata(par, &layout.symbols.symtab, tiny_metadata);
    let open_job = move |par: &bald_par::Par| {
        open_and_plan(
            par,
            OpenPlanRequest {
                output_transaction,
                storage,
                cache,
                path,
                files,
                job_layout: bald_output_build::JobLayout::of(layout),
                file_data_end: layout.image.file_data_end,
                slots: layout.image.incremental.uses_slots()
                    && matches!(layout.target.arch, bald_elf_types::Arch::X86_64 | bald_elf_types::Arch::X86),
                merge_writes: &layout.sections.merge_writes,
                prepared_output,
                streaming: route,
            },
        )
    };
    let (metadata, open_plan) = if tiny_metadata {
        (metadata_job(par), open_job(par))
    } else {
        bald_join::join(par, rayon::current_num_threads() == 1, metadata_job, open_job)
    };
    let SymbolMetadata { n_locals, local_bytes: local_meta, global_chunk: gchunk, global_bytes: global_meta } =
        metadata;
    let OpenPlan { output, jobs, spans, job_gaps, upfront, upfront_code } = open_plan?;
    let bald_output_prepare::OpenedOutput { file, reused, prepared_map } = output?;
    // Sizes are known from the layout-gathered symbols; the tables themselves
    // are assembled directly into the output mapping below. The per-chunk
    // name-byte totals also give the scatter bases that let that assembly
    // run in parallel.
    let (symtab_size, strtab_size, first_global) = if strip {
        (0u64, 0u64, 0u32)
    } else {
        let names: usize = local_meta.iter().sum::<usize>() + global_meta.iter().sum::<usize>();
        (
            (1 + n_locals as u64 + global_syms.len() as u64) * sym_size(layout.target.arch),
            (1 + names) as u64,
            (1 + n_locals + local_globals) as u32,
        )
    };

    let symtab_off = align_up(layout.image.file_data_end, 8);
    // Patch support: record where each input symbol's output symtab entry
    // lives, so a size-drift patch (--incremental) can repair st_size in
    // place, and a renamed input (rustc's codegen units, every link) its
    // FILE name. Only standalone objects with cache records keep theirs.
    let record = |par: &bald_par::Par| {
        bald_dso_interface_reads::note(cache, layout, files, resolution);
        if layout.image.incremental.uses_slots() {
            cache::record_text_slots(cache);
        } else if layout.image.incremental.enabled()
            && cache.is_enabled()
            && bald_elf_replace_admit::interior::referenced(par, layout.target.arch, files, resolution)
        {
            cache::record_interior_references(cache);
        }
        if !(cache.is_enabled() && !strip) {
            return;
        }
        if layout.image.pie
            && !layout.target.lld
            && bald_input_cache_state::incremental_enabled(cache.read())
            && layout.dynamic.info.as_ref().is_none_or(|info| !info.metadata.shared)
            && let (Some(path), Some(keys)) = (cache.read().cache_path(), cache.name_hash_keys())
        {
            let metadata = layout.dynamic.info.as_ref().map(|info| &info.metadata);
            let calls = metadata.and_then(|metadata| metadata.gnu_hidden_calls.as_deref());
            let local = metadata.map_or(&[][..], |metadata| &metadata.gnu_local_calls);
            bald_elf_replace_state::calls::write(
                path,
                cache.next_generation().0,
                calls.into_iter().flatten().flatten().map(|&(target, source)| {
                    let object = files[source.file.index()];
                    let name = object.sym_name(&object.symbols[source.sym.index()]);
                    (
                        (
                            name.len() as u32,
                            bald_input_name::name_bytes_hash(name),
                            bald_input_name::name_confirm(keys, name),
                        ),
                        target.get(),
                        source.file.get(),
                        local.binary_search(&target).is_ok(),
                    )
                }),
            );
        }
        cache::record_symtab_base(cache, symtab_off);
        bald_output_build::symbol_metadata::record_slots(cache, files, &layout.symbols.symtab);
        // And under `--icf`, what was folded into what, which the image
        // does not show: a re-placing patch must leave those bytes be.
        if bald_input_cache_state::incremental_enabled(cache.read())
            && let Some(path) = cache.read().cache_path()
        {
            let sections = &layout.sections;
            let unfolded = sections.icf_folded.is_empty();
            let (held, symbols, names) = if unfolded {
                Default::default()
            } else {
                bald_output_build::symbol_metadata::folds(
                    par,
                    files,
                    &layout.symbols.symtab,
                    &sections.placements,
                    &sections.outsecs,
                    &sections.icf_folded,
                )
            };
            bald_elf_replace_folds::Folds::new(held, symbols, names).write(path, cache.next_generation().0);
            // And which sections keep a collecting link's tables as they are.
            bald_output_kept::record_placements(par, files, layout, resolution, path, cache.next_generation().0);
        }
    };
    let strtab_off = symtab_off + symtab_size;
    let symbol_count = symtab_size / sym_size(layout.target.arch);
    // -z nosectionheader asked for an image with nothing after its last
    // section: no header table, and (since nothing could name them without
    // one) no `.shstrtab` either. `strip` is implied with it, so the symbol
    // tables are already gone and the file ends where the data does.
    let no_shdrs = layout.image.no_section_headers;
    let headers = section_names.headers(strtab_off + strtab_size, symbol_count, no_shdrs);
    let shoff = headers.shoff();
    let shnum = headers.count(layout.sections.order.len());
    let total_size = headers.file_size(layout.target.arch, symtab_off, layout.sections.order.len());
    let compare_reused = bald_output_compare_policy::for_output(total_size as usize, reused, file.as_ref());
    bald_output_content_tables::input_hash::prepare(cache, files, &jobs, !compare_reused && !streaming_write);
    let unwind = bald_output_record_copy::coverage::unwind_plan(layout, compare_reused)?;
    let preserved_unwind = unwind.is_some();
    let upfront = if compare_reused {
        let covered = bald_output_record_copy::coverage::plan(layout)?.into_iter().chain(unwind).collect();
        bald_output_prepare::subtract_covered(upfront, covered)
    } else {
        upfront
    };
    // Shrinking a reused output truncates its dirty page cache, which ext4
    // flushes synchronously first. When a post-link step rewrites the tail
    // (an in-place .gdb_index), keep the longer file: that step sets the
    // final length, normally the previous run's, and the bytes past
    // `total_size` are never read as part of this image.
    // Truncating an estimate-prepared fresh output drops its dirty excess
    // pages serially, so shrink beside the writes where that is safe.
    let (file, prepared_map, current_len) =
        bald_output_oversized::settle(file, prepared_map, reused, total_size, (output_transaction, path))?;
    let keep_length = reused && tail_follows && current_len > total_size || current_len == total_size && compare_reused;
    let shrink =
        bald_output_oversized::resize(file.as_ref().filter(|_| !keep_length), reused, (current_len, total_size))?;
    if let Some(file) = file.as_ref().filter(|_| output_transaction.staging().prefers_fresh_sparse()) {
        bald_output_prepare::allocate_sections(file, &layout.sections.outsecs, (symtab_off, total_size))?;
    }
    let debug_tail = match debug_file.filter(|_| !layout.image.incremental.enabled()) {
        Some(request) => request.open(
            par,
            output_transaction,
            &bald_output_split_map::Shape {
                outsecs: &layout.sections.outsecs,
                order: &layout.sections.order,
                headers_end: ehdr_size(layout.target.arch) + layout.image.phnum * phdr_size(layout.target.arch),
                tables: [(symtab_off, symtab_size), (strtab_off, strtab_size)],
                total_size,
            },
        )?,
        None => None,
    };
    // The x86-64 launcher's heap policy also blocks large folios on
    // ext4. Keep the restriction lifted through the faults, including
    // streaming writes to retained outputs. Otherwise workers contend
    // under the file's page-cache locks dirtying 4 KiB at a time.
    #[cfg(target_os = "linux")]
    let folios = bald_memory_advice::output_folios_if(|| {
        total_size >= 2 << 20
            && !bald_execution::embedded()
            && file.as_ref().is_some_and(bald_large_folio_output::large_folios)
    });
    let MappedOutput { mut map, prepared_covers_output } = map_output(
        par,
        MapRequest {
            compare_reused,
            path,
            file: file.as_ref(),
            prepared_map,
            total_size,
            symtab_off,
            section_bytes: section_file_bytes(&layout.sections.outsecs),
            sparse_output: output_transaction.staging().prefers_fresh_sparse(),
            reused,
            streaming_write,
            upfront: &upfront,
            upfront_code: (&upfront_code, layout.target.arch, layout.target.lld),
            stored: &bald_output_prepare::stored_ranges(&layout.sections.outsecs, (symtab_off, total_size)),
            tail: debug_tail,
        },
    )?;
    let (map, written) = par.in_place_scope(|_, scope| {
        scope.spawn(|par, _| record(par));
        use bald_output_unmap::pages::FilePages;
        let (out, pages) = if file.is_none() {
            FilePages::none(map.bytes_mut())
        } else {
            // SAFETY: the transaction owns a writable shared file mapping. Its
            // dirty page-cache bytes survive discard and there is no external
            // writer. The borrow ends before the map can be resized or dropped.
            unsafe { FilePages::bind(map.bytes_mut()) }
        };
        let written = write_parallel(
            par,
            ParallelWriteRequest {
                out,
                pages,
                inputs: ParallelWriteInputs {
                    report_errors,
                    reuse,
                    cache,
                    files,
                    resolution,
                    layout,
                    interp_path,
                    image_edits,
                    apply_dynamic_relocs,
                },
                content: ContentWritePlan { jobs: &jobs, spans: &spans, job_gaps: &job_gaps, debug_blobs },
                tail: TailWritePlan {
                    symbols: bald_output_tail::SymbolTablePlan {
                        local_chunks: &layout.symbols.symtab.local_chunks,
                        global_syms: &layout.symbols.symtab.global_syms,
                        local_meta: &local_meta,
                        global_meta: &global_meta,
                        gchunk,
                        strip,
                        symtab_off,
                        symtab_size,
                        strtab_off,
                        strtab_size,
                        first_global,
                    },
                    sections: headers,
                    shnum,
                },
                mode: ParallelWriteMode {
                    compare_reused,
                    preserved_unwind,
                    reused,
                    prepared_covers_output,
                    retained_merge_bytes,
                    streaming: route,
                },
            },
        );
        (map.finish(), written)
    });
    #[cfg(target_os = "linux")]
    drop(folios);
    let mut map = map?;
    let out = &mut map[..total_size as usize];
    let ParallelWriteResult {
        discarded_content,
        content_partials,
        tail_partials,
        boundary_chunk,
        tail_chunk,
        hash_id,
        rooms,
    } = written?;

    if let Some(shrink) = shrink {
        shrink.join().map_err(|_| anyhow::anyhow!("output truncation panicked"))??;
    }

    if !hash_id {
        write_elf_headers(par, out, bald_output_header_layout::of(layout), shoff, shnum)?;
    }

    if !no_shdrs && layout.dynamic.info.as_ref().is_some_and(|d| d.layout.android_reloc_count > 0) {
        bald_android_relocs::finalize_headers(
            out,
            &layout.sections.outsecs,
            &layout.sections.order,
            shoff as usize,
            (!layout.target.arch.is_32bit(), layout.target.arch.big_endian(), layout.target.arch.uses_rela()),
        )?;
    }
    // The descriptor is the final write because hash IDs cover everything
    // else in the finished output.
    #[cfg(target_os = "linux")]
    let snapshot = final_bytes
        && !tail_follows
        && storage.is_one_shot()
        && cache.is_enabled()
        && !bald_input_cache_io::output_digest::forked()
        && layout
            .metadata
            .build_id
            .as_ref()
            .is_some_and(|m| m.value.hash_len() == Some(bald_output_digest::DIGEST_LEN))
        && out.len() as u64 >= bald_retained_build_id::MIN_SIZE
        && rayon::current_thread_index().is_some()
        && rayon::current_num_threads() > 1
        && bald_output_retain::driven_by_rustc(files.iter().map(|file| file.name))
        && file.as_ref().is_some_and(bald_retained_build_id::supported);
    #[cfg(not(target_os = "linux"))]
    let snapshot = false;
    bald_output_build_id::write_build_id(
        par,
        bald_output_build_id::BuildIdRequest {
            snapshot,
            cache,
            out,
            build_id: layout
                .metadata
                .build_id
                .as_ref()
                .filter(|metadata| !layout.sections.outsecs[metadata.section].is_nobits())
                .map(|metadata| {
                    (
                        bald_output_notes::note_offset(
                            &layout.sections.outsecs,
                            &layout.sections.linker_contents,
                            metadata.section,
                        ) + 16,
                        &metadata.value,
                    )
                }),
            content_partials: &content_partials,
            tail_partials: &tail_partials,
            boundary_chunk,
            tail_chunk,
            zero_chunks: &bald_output_digest::whole_chunks(&rooms, usize::MAX),
            // Rehash any post-link rewrite from this state to cover final bytes.
            retain: retained_build_id.filter(|_| tail_follows || !final_bytes),
            digests: cache::output_digests(cache.read())
                .filter(|d| final_bytes && !tail_follows && (d.required() || file.as_ref().is_some_and(needed))),
        },
    );

    bald_relink_lazy_capture::capture(cache, files, layout, out, final_bytes && !tail_follows);

    let Some(file) = file else {
        // Conversions and debug indexes reopen the output by its path.
        anyhow::ensure!(image.is_none() && !tail_follows, "this output cannot be written to memory");
        output_transaction.memory().context("output has neither a file nor memory")?.set(map);
        return Ok(None);
    };
    if let Some(image) = image.filter(|_| debug_file.is_none() || debug_tail.is_some()) {
        let finished = bald_output_unmap::FinishedImage { file, map, len: total_size as usize };
        image.set(finished).map_err(|_| anyhow::anyhow!("output mapping already retained"))?;
        return Ok(None);
    }

    // No msync: coherent page-cache bytes are written back by the kernel;
    // an explicit flush would serialize I/O for no correctness benefit.
    //
    // The munmap DOES stay on the critical path, and must: a writable shared
    // mapping holds the inode's writecount, so a build that links and then
    // executes the output gets ETXTBSY until it is gone.
    //
    // On Linux the completed mapping's PTEs are discarded first (MADV_DONTNEED
    // keeps the dirty page-cache bytes); the drop below still releases the
    // writecount before the caller is notified. When .gdb_index is built from
    // this image next, the caller joins a background teardown after it.
    // Only execve refuses a writably mapped file, so an output nothing
    // executes may also be unmapped after the release.
    if (tail_follows || teardown_after_release && !defer_close)
        && !bald_output_prepare::small_device_image(layout.target.arch, total_size)
    {
        return Ok(Some(bald_output_unmap::discard_in_background(map)));
    }
    if !reused {
        bald_output_unmap::discard_fresh_pages(par, &mut map, total_size as usize, streaming_write);
    } else if !discarded_content {
        bald_output_unmap::discard_pages(par, &mut map, 0..total_size as usize);
    }
    drop(map);
    if defer_close {
        bald_output_unmap::close_at_exit(file);
    }
    Ok(None)
}
