use bald_args_elf::BuildId;
use bald_error_core::ErrorKind;
use bald_input_format::InputFormat;
use bald_native_types::{CliFailure, Completion, Invocation, LinkRequest, NativeBackend};
use bald_pe_driver_types::GnuBuildId;
use bald_pool as pool;

pub fn link(argv: &[&str], invocation: Invocation) -> Result<Completion, CliFailure> {
    bald_native_runtime::link(argv, invocation, Some(InputFormat::Coff), &Backend)
}

pub struct Backend;

impl NativeBackend for Backend {
    fn link<'arg: 'link, 'link>(
        &self,
        par: &bald_par::Par,
        request: LinkRequest<'arg, 'link, '_>,
    ) -> bald_error_core::Result<()> {
        let LinkRequest {
            command_line,
            input_context,
            diagnostics,
            output_transaction,
            args,
            timer,
            execution,
            cache_commit,
            pe_route,
            ..
        } = request;
        // lld's MinGW driver takes no version script.
        let lld = args.pe.lld_link || args.pe.lld_mingw || args.elf.linking.ld_lld;
        // GNU ld PR 6744: PE has no dynamic symbol table to export to.
        if args.elf.linking.export_dynamic && !args.pe.lld_link {
            diagnostics.warn(format_args!(
                "--export-dynamic is not supported for PE targets, did you mean --export-all-symbols?"
            ));
        }
        if let Some(file) = args.elf.linking.just_symbols.first() {
            return Err(bald_error::message(
                ErrorKind::UnsupportedFeature,
                format!("--just-symbols={file} is not supported for PE targets"),
            ));
        }
        let version_script = args.elf.dynamic.version_script.as_ref().filter(|_| !lld);
        let repeated;
        let (defsyms, defsym_aliases) = if args.elf.script.defsyms_only
            && let Some(sections) = &args.elf.script.script_sections
        {
            repeated = (!lld)
                .then(|| bald_pe_command_symbols::absolute::command_line_assignments(sections))
                .flatten()
                .ok_or_else(|| {
                    bald_error::message(
                        ErrorKind::UnsupportedFeature,
                        "--defsym takes only numeric assignments or a symbol name in a PE link",
                    )
                })?;
            (repeated.values.as_slice(), repeated.aliases.as_slice())
        } else {
            (args.elf.dynamic.defsyms.as_slice(), args.elf.dynamic.defsym_aliases.as_slice())
        };
        if lld && let Some((name, _)) = defsyms.iter().find(|(_, value)| *value > u64::from(u32::MAX)) {
            return Err(bald_error::message(
                ErrorKind::UnsupportedFeature,
                format!("--defsym {name}: a PE absolute symbol is a nonempty name with a 32-bit value"),
            ));
        }
        let mut request = bald_pe_driver_types::LinkRequest {
            command_line,
            common: args.common,
            section_starts: &args.elf.layout.section_start,
            script_sections: args.elf.script.script_sections.as_deref().filter(|_| !args.elf.script.defsyms_only),
            script_machines: (args.elf.script.script_targets.iter().map(String::as_str))
                .chain(args.elf.script.script_output_arch.as_deref())
                .map(|target| Ok((bald_pe_input_policy::target_machine(target)?, target)))
                .collect::<anyhow::Result<_>>()
                .map_err(|error| bald_error::message(ErrorKind::UnsupportedFeature, error.to_string()))?,
            ignore_ir_undefined: matches!(
                args.elf.linking.unresolved,
                bald_args_elf::Unresolved::IgnoreAll | bald_args_elf::Unresolved::IgnoreInObjectFiles
            ),
            retry_archive_selection: false,
            ld_lld: args.elf.linking.ld_lld,
            worker_route: pe_route,
            output_transaction,
            noinhibit_exec: !lld && args.elf.linking.noinhibit_exec,
            options: args.pe,
            print_map: args.elf.diagnostics.print_map,
            diagnostics,
            gc_sections: args.elf.layout.gc_sections,
            icf: match args.common.icf {
                bald_args_common::IcfArg::None => bald_pe_write_plan::IcfMode::None,
                bald_args_common::IcfArg::Safe => bald_pe_write_plan::IcfMode::Safe,
                bald_args_common::IcfArg::All => bald_pe_write_plan::IcfMode::All,
            },
            incremental: args.elf.linking.incremental,
            incremental_requested: args.elf.linking.incremental_requested,
            undefined: &args.elf.dynamic.undefined,
            require_defined: &args.elf.dynamic.require_defined,
            version_script,
            wrap: &args.elf.dynamic.wrap,
            defsyms,
            defsym_aliases,
            gnu_build_id: args.elf.layout.build_id.as_ref().map(gnu_build_id),
            retain_symbols: args.elf.linking.retain_symbols.as_deref(),
            omagic: args.elf.layout.magic == bald_args_elf::Magic::OMagic,
        };
        // GNU ld writes a relocatable COFF object and places sections at
        // fixed addresses; bald does neither for PE, so refuses as ld.lld's
        // MinGW driver does.
        if args.common.relocatable {
            return Err(bald_error::message(
                ErrorKind::UnsupportedFeature,
                "-r/-i/-Ur (relocatable output) is not supported in a PE link",
            ));
        }
        if lld && !args.elf.layout.section_start.is_empty() {
            return Err(bald_error::message(
                ErrorKind::UnsupportedFeature,
                "--section-start, -Ttext, -Tdata and -Tbss are not supported in a PE link",
            ));
        }
        if let Some(input) = args.common.inputs.iter().find(|input| input.binary && lld) {
            let name = match &input.kind {
                bald_args_common::InputKind::File(path) => path.to_string(),
                bald_args_common::InputKind::NativeFile(path) => path.display().to_string(),
                bald_args_common::InputKind::ScriptFile(file) => file.path.display().to_string(),
                bald_args_common::InputKind::Lib(name) | bald_args_common::InputKind::Framework(name) => name.clone(),
            };
            return Err(bald_error::message(
                ErrorKind::UnsupportedFeature,
                format!("{name}: -b binary inputs are not supported in a PE link"),
            ));
        }
        let mut retry_selection = false;
        if !request.print_map
            && let Some(result) = bald_pe_driver_relink::relink::try_relink(
                par,
                input_context,
                cache_commit,
                &request,
                timer,
                &mut retry_selection,
            )
        {
            return result;
        }
        request.retry_archive_selection = retry_selection;
        // Price only cold deferred Linux links: cache hits avoid metadata
        // probes and explicit worker settings remain authoritative.
        let estimate = (cfg!(target_os = "linux")
            && execution.defer_pool
            && pool::allows_automatic_route(execution.runtime.workers, args.common.threads))
        .then(|| bald_elf_estimate::input_bytes_estimate(&args.common.inputs));
        if let Some(estimate) = &estimate {
            request.worker_route = pool::pe_small_route(
                execution.runtime.workers,
                args.common.threads,
                args.common.inputs.len(),
                estimate.bytes,
            )
            .or_else(|| {
                // Do not price them again when they are known to be few.
                let short = estimate.bytes.is_some_and(|bytes| bytes < bald_jobserver::SHORT_LINK_BYTES);
                (!short)
                    .then(|| pool::pe_route(execution.runtime.workers, args.common.threads, &args.common.inputs))
                    .flatten()
            });
        }
        let workers = request.worker_route.map(|route| route.bootstrap_workers);
        // What the full link took, for patches to be measured against.
        let incremental = request.incremental;
        let started = std::time::Instant::now();
        let one_shot = input_context.storage().is_one_shot();
        let input_bytes = estimate.as_ref().and_then(|estimate| estimate.bytes);
        let mut run = |par: &bald_par::Par| {
            // Not before the relink above: a null link needs no prices, nor a
            // pool to price on.
            if one_shot {
                bald_elf_estimate::bound_pe_huge_pages(par, &args.common.inputs, input_bytes);
                // Not before the bound: advice for the whole heap is given
                // here, and unbounded cost Debug Clang's link 7%.
                bald_memory_advice::process_heap::advise();
                bald_bumpalloc::prefer_huge_pages();
            }
            let linked = bald_pe_driver::link(par, input_context, cache_commit, &request, timer);
            if incremental && linked.is_ok() {
                let micros = u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX);
                bald_pe_incr_files::note_full_link(input_context.cache_read(), micros);
            }
            linked
        };
        if execution.defer_pool {
            let requested = workers.or(args.common.threads);
            let initial = if one_shot && pool::threads(execution.runtime.workers, requested) == 1 {
                pool::build_for_link(rayon::ThreadPoolBuilder::new().num_threads(1), true, None)
            } else if let Some(estimate) = estimate.filter(|_| workers.is_none()) {
                // Past the small route, size the pool to the inputs, as for
                // ELF: a 6 MB SQLite link took 1.4 s of CPU for 49 ms with 48
                // workers, and 44 ms of CPU for 34 ms with two.
                let builder = pool::sized_builder(
                    execution.runtime.workers,
                    args.common.threads,
                    args.common.inputs.len(),
                    estimate.bytes,
                    estimate.two_direct_files,
                    estimate.small_dynamic_link,
                );
                pool::build_for_link(builder, one_shot, estimate.bytes)
            } else {
                pool::build(execution.runtime.workers, requested)
            };
            pool::install_one_shot(
                initial.map_err(|error| bald_error::categorize(ErrorKind::Environment, error))?,
                one_shot,
                run,
            )
        } else {
            run(par)
        }
    }
}

/// The CodeView GUID GNU ld writes for a `--build-id` style. A style that
/// fixes it: `0x<hex>` zero-padded or cut to 16 bytes, read as a big-endian
/// GUID and stored little-endian; `uuid`'s random bytes as they are.
fn gnu_build_id(style: &BuildId) -> GnuBuildId {
    match style {
        BuildId::Hash(_) => GnuBuildId::Hashed,
        BuildId::Uuid(bytes) => GnuBuildId::Fixed(**bytes),
        BuildId::Hex(bytes) => {
            let mut guid = [0u8; 16];
            let len = bytes.len().min(16);
            guid[..len].copy_from_slice(&bytes[..len]);
            guid[..4].reverse();
            guid[4..6].reverse();
            guid[6..8].reverse();
            GnuBuildId::Fixed(guid)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{BuildId, GnuBuildId, gnu_build_id};

    #[test]
    fn hex_build_ids_become_guids_as_gnu_ld_writes_them() {
        let hex = BuildId::Hex((1..=18).collect());
        assert_eq!(gnu_build_id(&hex), GnuBuildId::Fixed([4, 3, 2, 1, 6, 5, 8, 7, 9, 10, 11, 12, 13, 14, 15, 16]));
        let short = BuildId::Hex(vec![0x12, 0x34]);
        let mut guid = [0u8; 16];
        guid[2..4].copy_from_slice(&[0x34, 0x12]);
        assert_eq!(gnu_build_id(&short), GnuBuildId::Fixed(guid));
        assert_eq!(gnu_build_id(&BuildId::Hash(bald_args_elf_formats::BuildIdHash::Sha1)), GnuBuildId::Hashed);
    }
}
