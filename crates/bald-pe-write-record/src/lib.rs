//! What a PE link records for the next patch: the inputs' record and the
//! image's re-placing state (`bald_pe_write_link`).
pub mod members;
use bald_coff::CoffObject;
use bald_coff_archive::ShortImport;
use bald_pe_image_layout::symbols;
use bald_pe_incremental::incremental;
use bald_pe_security as security;
use bald_pe_write_plan::{PeOptions, StateBytes};

/// States of about this size or more are encoded only as they are written.
const STREAMED: usize = 16 << 20;

/// The archives' record, the objects' digests and the re-placing state.
pub type Inputs = (bald_pe_write_plan::ArchiveRecord, Option<bald_pe_incr_state::state::State<'static>>, Vec<[u8; 16]>);
/// The PDB's patch records: per object, C13 patches, module states and contribution CRCs.
pub type PdbRecords<'r> = (&'r [Vec<bald_pdb_model::C13Patch>], &'r [Vec<u8>], &'r [Vec<bald_pdb_model::SectionCrc>]);
pub type Link<'l, 'a> =
    (&'l bald_pe_write_prepare::Prepared<'a>, &'l symbols::Symbols<'a>, &'l symbols::ImportAddresses);

/// The archives' record, worked out alongside the link: wait for it. Where
/// it may still be in the making, call this outside the pool that makes it:
/// a worker waiting for part of the record may take the caller's job, which
/// would then wait for the record below it on the same stack.
pub fn archives(opts: &PeOptions) -> bald_pe_write_plan::ArchiveRecord {
    opts.incremental_archives
        .as_ref()
        .and_then(|receiver| receiver.with(|receiver| receiver.recv().ok()))
        .unwrap_or_default()
}

/// What the next patch's state records of the inputs and the link's layout.
pub fn record_inputs<'a>(
    par: &bald_par::Par,
    archives: bald_pe_write_plan::ArchiveRecord,
    (objects, imports, opts): (&'a [CoffObject<'a>], &[ShortImport], &PeOptions),
    (prepared, symbols, import_addresses): Link<'_, 'a>,
    (interiors, tls_alignments, security, sentinels): (
        &bald_pe_incr_refs::CodeReferences,
        &[(u32, u16)],
        &security::Security,
        bool,
    ),
    file: &[u8],
) -> Inputs {
    let digests: Vec<[u8; 16]> = prepared.debug_plan.as_ref().map_or_else(
        || {
            use rayon::prelude::*;
            par.iter(objects).map(bald_pe_write_plan::coff_content_digest).collect()
        },
        |plan| plan.object_digests.clone(),
    );
    let empty = rustc_hash::FxHashSet::default();
    let state = if sentinels {
        None
    } else {
        let state = bald_pe_incr_record::record(
            par,
            &bald_pe_incr_record_types::Inputs {
                objects,
                options: opts,
                symtab_policy: &bald_pe_incr_symbol_policy::encode(opts),
                code: interiors,
                tls_alignments,
                guard: security.snapshot(prepared, symbols, import_addresses),
                guard_pending: security.pending(),
                prepared,
                definitions: &symbols.definitions,
                absolutes: &symbols.absolutes,
                unresolved: &symbols.unresolved,
                local_rvas: &symbols.local_rvas,
                import_slots: &import_addresses.slots,
                import_thunks: &import_addresses.thunks,
                hot: opts.incremental_inputs.as_ref().unwrap_or(&empty),
                archives: &archives.digests,
                indexes: &archives.indexes,
                importable: &archives.importable,
                offers: &archives.offers,
                digests: &digests,
                pdb_states: &[],
                image: file,
                entry: &opts.image.entry,
                ignore_local_imports: opts.ignore_local_imports,
                guid_imports: (prepared.debug_plan.as_ref())
                    .is_some_and(|d| d.record_size != 0 && !d.unsigned_record)
                    .then_some(imports)
                    .filter(|_| opts.build_id.fixed_guid().is_none()),
            },
        );
        (prepared.symbols.local_weak.is_empty() || state.binding_root != [0; 16]).then_some(state)
    };
    (archives, state, digests)
}

/// The next patch's snapshot of the image and its encoded re-placing state.
pub fn snapshot<'a>(
    par: &bald_par::Par,
    recorded: Option<Inputs>,
    (objects, imports, opts): (&'a [CoffObject<'a>], &[ShortImport], &PeOptions),
    (prepared, symbols, import_addresses): Link<'_, 'a>,
    (file, protected, pseudo_state): (&[u8], Option<usize>, Option<Vec<u8>>),
    (patches, states, crcs): PdbRecords<'_>,
) -> (Option<Vec<u8>>, Option<StateBytes>) {
    // A section-backed private weak source gained native admission above.
    // If its election/placement forest cannot publish, retain the previous
    // full-link behavior rather than introducing an unproved in-slot snapshot.
    let recorded = recorded.filter(|(_, state, _)| {
        state.is_some()
            || prepared.symbols.local_weak.iter().all(|alias| {
                objects[alias.object].symbols.at(alias.target.index()).section_number
                    == bald_coff_types::IMAGE_SYM_ABSOLUTE
            })
    });
    let incremental = recorded.map(|(archives, state, digests)| {
        let fallback = bald_pe_incr_record::fallback::inputs(objects, prepared, opts, state.is_some());
        let image_digest = state.as_ref().map(|state| state.image_hash);
        par.join(
            |par| {
                incremental::record(
                    par,
                    objects,
                    imports,
                    prepared,
                    file,
                    protected,
                    patches,
                    (
                        if opts.image.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386 && file.len() <= 1 << 20 {
                            opts.incremental_inputs.as_ref()
                        } else {
                            fallback.as_ref().or(opts.incremental_inputs.as_ref())
                        },
                        fallback.as_ref().or(opts.incremental_inputs.as_ref()),
                    ),
                    &archives.digests,
                    symbols,
                    import_addresses,
                    opts,
                    states,
                    crcs,
                    &digests,
                    image_digest,
                )
            },
            |par| {
                state.map(|mut state| {
                    state.pseudo = pseudo_state.and_then(|bytes| {
                        bald_pe_incr_pseudo_record::record(
                            par,
                            &bytes,
                            &archives.auto_imports,
                            prepared,
                            opts,
                            objects,
                            &state.objects,
                        )
                    });
                    bald_pe_incr_record::add_pdb_states(&mut state, states);
                    if state.names.bytes().len() + bald_pe_incr_model::tail_hint(&state.objects) < STREAMED {
                        StateBytes::Whole(state.encode())
                    } else {
                        StateBytes::Streamed(Box::new(move |write| state.stream(write)))
                    }
                })
            },
        )
    });
    let (incremental, state) = incremental.unzip();
    (incremental, state.flatten())
}
