#!/usr/bin/env bash
# Lean 4.12.0 with its bundled standard library, plus the workspace Rust compiler.
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )) || [[ -n "${1:-}" && "$1" != --images && "$1" != --dynamic ]]; then
    echo "usage: $0 [--images|--dynamic]" >&2
    exit 2
fi
# Image checks run thousands of links. Collect orphaned linker children
# even in containers whose PID 1 does not wait for them.
if [[ -n "${1:-}" && "$OSTYPE" == linux* && "${BALD_TEST_SUBREAPER:-}" != 1 ]]; then
    exec python3 scripts/test-subreaper.py bash scripts/check-relr-proof.sh "$@"
fi
# Keep a partial run visible when external artifacts have not been supplied.
sources=(BALD_LINUX_BINFMT BALD_GLIBC_TLS_SOURCE BALD_GLIBC_WAIT_SOURCE)
if [[ -n "${1:-}" ]]; then
    sources+=(BALD_GLIBC_LOADER BALD_PORTABLE_SYSROOTS BALD_CROSS_SYSROOTS
              BALD_GUEST_SYSROOTS BALD_GUEST_RTLD)
fi
for var in "${sources[@]}"; do
    if [[ -z "${!var:-}" ]]; then
        echo "Optional input unset ($var)" >&2
    fi
done
# Source pins and the generated header model need neither Cargo nor Lean.
python3 verification/dyn_headers.py --check

out=$(mktemp -d)
# Join outstanding checks even on an early exit, before removing their inputs.
trap 'wait; rm -r -- "$out"' EXIT
export LEAN_PATH="$out"

dynamic_replays=()
if [[ -n "${1:-}" ]]; then
    dynamic_replays=(
        --exe DynLinkReplay --exe DynDemandReplay --exe DynInvocationReplay --exe DynProofReplay
        --exe DynPublishReplay --exe DynRootsReplay --exe DynShardReplay --exe DynTlsUseReplay
        --exe DynGcReplay --exe DynGcComdatReplay --exe DynArchiveReplay --exe DynScriptReplay
        --exe DynVariantTlsReplay --exe DynVariantPltReplay
        --exe DynMirReplay --exe DynPlaceReplay --exe DynMergeReplay
        --exe DynOrderReplay --exe DynBackendReplay
        --exe DynRuntimeReplay --exe DynMachineReplay --exe DynGlibcReplay --exe DynDtvReplay
        --exe DynCopyReplay --exe DynParityReplay --exe DynPortableReplay --exe DynDsoReplay
        --exe DynHashReplay --exe DynLifecycleReplay --exe DynFlowInputReplay --exe DynThinReplay
    )
fi

compile_modules() {
    python3 ../scripts/compile-lean.py "${dynamic_replays[@]}" "$@" \
        RelrDynamic RelrDynamicElf DynDirectory DynDependencies \
        DynHash DynVersionTypes DynVersion DynResolve DynAbi DynApply DynObject DynGroup \
        DynLookup DynContract DynLoaded DynLazy DynLazyGroup DynLifecycle DynTls DynTlsElf \
        DynIfunc DynIfuncElf DynCopy DynMixed DynMixedElf \
        DynSearch DynSearchVerify DynIncremental DynIncrementalPhysical DynWriterMir DynWriter \
        DynLayoutMir DynLayout DynLayoutWriter DynEncodeMir DynEncode DynIncrementalBare \
        DynImportsMir DynImports DynRuntime DynRuntimeElf DynRuntimeEffects DynRuntimeTls \
        DynLifetime DynLifetimeRuntime DynDtv DynDtvRuntime \
        DynConcurrent DynConcurrentRuntime DynConcurrentGroup DynPortable DynSpecial \
        DynSpecialGroup DynEmitMir DynEmit DynEmitRuntime \
        DynKernelBase DynKernelC DynKernel DynKernelGroup DynAlloc \
        DynParity DynParityGroup DynParityProof DynMachine DynMachineRun DynMachineEager DynMachineThreads \
        DynUnified DynUnifiedAlloc DynUnifiedElf DynGlibcCode DynGlibcImage DynGlibc \
        DynGlibcLookup DynFutex DynFlowMir DynFlow DynFlowFile DynFlowInput \
        DynSelectMir DynSelect DynSelectImage DynSelectInput DynIndexMir DynIndex DynWireMir DynWire \
        DynPltX86Mir DynPltX86 DynPltX86Image DynPltExtra DynPltArchRust DynPltArch \
        DynTlsLayoutMir DynTlsLayout \
        DynRust DynRustCode DynRustCalls DynRustRetain DynRustProvider \
        DynArchiveMir DynArchive DynArchiveInput DynGc DynGcElf \
        DynPlaceMir DynPlace DynPlaceLoad DynPlaceImage DynMergeRust DynMerge DynMergeImage DynMergePool \
        DynOrderInput DynOrderMir DynOrderScatter DynOrderSort DynOrder DynBackendMir DynBackend \
        DynArchiveQueueMir DynArchiveQueue DynGcComdat DynPlaceScriptMir DynPlaceScript \
        DynBackendAuthMir DynBackendAuth DynBackendAuthPool \
        DynLink DynLinkInput DynLinkImage \
        DynRustNested DynDemand DynExport DynExportIndex DynTlsUse \
        DynHeadersRust DynHeaders DynHeadersAlloc DynHeadersFinal \
        DynScratchMir DynScratch DynScratchCopy DynScratchX86 \
        DynScratchSplit DynPublish \
        DynComplete \
        DynMirDecode DynMirFrame DynMirLoop DynMirRun DynMirProvider DynMirOutput \
        DynThinIndex DynThin DynThinExtract DynProofInput DynProof DynProofRows DynInvocation \
        DynRestartSource DynRestart DynRestartReset DynRestartOrder \
        DynLtoMir DynLto DynLtoArchive \
        DynScriptTable DynScriptParse DynScriptEval DynScriptOrder DynScriptPlan DynScriptImage DynScriptClaims \
        DynRegion DynRegionOverlay DynRegionPhdr DynRegionImage \
        DynRoots DynRootsGc \
        DynScanMir DynScan DynScanInput DynScanSynthetic DynScanFlow DynScanImage \
        DynVariantTls DynVariantImage DynVariantPlt \
        DynShard DynShardPool DynProbe DynFastProbe DynProbeBits DynPhysicalProbe DynDsoPolicy \
        DynCheck DynAuditAll
}

# The writer probes need this linker build anyway. Collect MIR while
# rustc builds its libraries, preserving any caller's compiler wrapper.
prepare_mir() {
    unset BALD_MIR_DIR
    if [[ -n "${RUSTC_WRAPPER:-}" || -n "${RUSTC_WORKSPACE_WRAPPER:-}" ||
          -n "${CARGO_BUILD_RUSTC_WRAPPER:-}" || -n "${CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER:-}" ]]; then
        return
    fi
    export BALD_MIR_DIR="$out/mir"
    mkdir "$BALD_MIR_DIR"
    RUSTC_WRAPPER="$PWD/scripts/emit-proof-mir.sh" cargo build --locked -p bald-elf --no-default-features
}

check_dynamic_mir() {
    python3 verification/proof_mir.py bald-output-dyn-meta "$out/dyn-writer.mir"
    python3 verification/dyn_writer.py --mir "$out/dyn-writer.mir" --check --native
    python3 verification/proof_mir.py bald-layout-dyn-strings "$out/dyn-layout.mir"
    python3 verification/dyn_layout.py --mir "$out/dyn-layout.mir" --check
    cargo test --locked -p bald-layout-dyn-strings --lib version_probe
    python3 verification/proof_mir.py bald-elf-replace-dynsym "$out/dyn-imports.mir"
    python3 verification/dyn_imports.py --mir "$out/dyn-imports.mir" --check
    python3 verification/dyn_emit.py --check
    python3 verification/dyn_flow.py --check
    python3 verification/dyn_select.py
    python3 verification/dyn_index.py
    python3 verification/dyn_plt_x86.py --check
    python3 verification/dyn_plt_arch.py --check
    python3 verification/dyn_tls_layout.py --check
    python3 verification/dyn_wire.py --replay
    python3 verification/dyn_archive.py --check
    python3 verification/dyn_place.py --check
    python3 verification/dyn_merge.py --check
    python3 verification/dyn_order.py
    python3 verification/dyn_backend.py --check
    python3 verification/dyn_archive_queue.py --check
    python3 verification/dyn_archive_queue.py --native
    python3 verification/dyn_place_script.py --check
    python3 verification/dyn_backend_auth.py --check
    python3 verification/dyn_scratch.py --check
    python3 verification/dyn_restart.py --check
    python3 verification/dyn_lto.py --check
    python3 verification/dyn_script.py --check
    python3 verification/dyn_region.py --check
    python3 verification/dyn_scan.py --check
    python3 verification/dyn_endian.py
    if [[ -n "${BALD_GLIBC_WAIT_SOURCE:-}" ]]; then
        python3 verification/dyn_futex.py "$BALD_GLIBC_WAIT_SOURCE"
    fi
    if [[ -n "${BALD_LINUX_BINFMT:-}" ]]; then
        python3 verification/dyn_kernel.py "$BALD_LINUX_BINFMT"
    fi
    python3 verification/dyn_encode.py --mir "$out/dyn-imports.mir" --check
}

check_dynamic_runtime() {
    local linker=$1 alloc=()
    python3 verification/dyn_runtime.py --linker "$linker"
    if [[ -n "${BALD_GLIBC_TLS_SOURCE:-}" ]]; then
        alloc=(--source "$BALD_GLIBC_TLS_SOURCE")
    fi
    python3 verification/dyn_kernel_native.py --linker "$linker"
    python3 verification/dyn_alloc.py --linker "$linker" "${alloc[@]}"
    python3 verification/dyn_machine.py --linker "$linker"
    python3 verification/dyn_portable.py --linker "$linker"
}

check_dynamic_threads() {
    local linker=$1 glibc=()
    if [[ -n "${BALD_GLIBC_LOADER:-}" ]]; then
        glibc=(--loader "$BALD_GLIBC_LOADER")
    fi
    python3 verification/dyn_unified.py --linker "$linker"
    python3 verification/dyn_glibc.py --linker "$linker" "${glibc[@]}"
    python3 verification/dyn_lifetime.py --linker "$linker"
    python3 verification/dyn_concurrent.py --linker "$linker"
    python3 verification/dyn_dtv.py --linker "$linker"
    python3 verification/dyn_parity.py --linker "$linker"
}

check_dynamic_images() {
    cargo build --locked -p bald-elf --features lto
    python3 verification/dyn_lto.py --linker "${CARGO_TARGET_DIR:-target}/debug/bald-elf"
    # Share this build's exact library paths with the dynamic and static probes.
    cargo build --locked -p bald-elf --no-default-features --message-format=json-render-diagnostics \
        > "$out/elf-artifacts.jsonl"
    export BALD_LEAN_BIN="$out"
    export BALD_ELF_ARTIFACTS="$out/elf-artifacts.jsonl"
    local cross=()
    local clang
    clang="${CLANG:-$(command -v clang-22 || command -v clang)}"
    if [[ -n "${BALD_CROSS_SYSROOTS:-}" ]]; then
        cross=(--sysroots "$BALD_CROSS_SYSROOTS")
    fi
    local linker="${CARGO_TARGET_DIR:-target}/debug/bald-elf"
    # Each group uses private fixture directories. Keep Cargo builds
    # in the foreground and check both background groups before continuing.
    local runtime threads
    check_dynamic_runtime "$linker" &
    runtime=$!
    check_dynamic_threads "$linker" &
    threads=$!
    python3 verification/dyn_native.py --linker "$linker"
    python3 verification/relr_dynamic.py --linker "$linker"
    python3 verification/dyn_hash_native.py --linker "$linker"
    python3 verification/dyn_version_native.py --linker "$linker"
    python3 verification/dyn_search.py --linker "$linker"
    python3 verification/dyn_interposition.py --linker "$linker"
    python3 verification/dyn_incremental.py --linker "$linker"
    python3 verification/dyn_abi.py --linker "$linker"
    python3 verification/dyn_lazy.py --linker "$linker"
    python3 verification/dyn_lifecycle.py --linker "$linker"
    python3 verification/dyn_tls.py --linker "$linker"
    python3 verification/dyn_ifunc.py --linker "$linker"
    python3 verification/dyn_copy.py --linker "$linker"
    python3 verification/dyn_mixed.py --linker "$linker"
    wait "$runtime"
    wait "$threads"
    # The reference linker reuses the production libraries outside
    # the changed table's dependency chain. Keep each group's rebuilt
    # crates and fixtures in private directories.
    local shard links
    (
        python3 verification/dyn_shard.py --linker "$linker" --build-exact
        python3 verification/dyn_tls_use.py --linker "$linker"
        python3 verification/dyn_headers.py --linker "$linker"
        python3 verification/dyn_publish.py --linker "$linker"
        python3 verification/dyn_roots.py --linker "$linker"
    ) &
    shard=$!
    (
        python3 verification/dyn_link.py --linker "$linker"
        python3 verification/dyn_demand.py --linker "$linker"
        python3 verification/dyn_proof.py --linker "$linker"
        python3 verification/dyn_mir.py --linker "$linker"
        python3 verification/dyn_script.py --linker "$linker"
        python3 verification/dyn_region.py --linker "$linker"
        python3 verification/dyn_scan.py --linker "$linker"
        python3 verification/dyn_variant.py --linker "$linker"
    ) &
    links=$!
    python3 verification/dyn_emit.py --linker "$linker"
    python3 verification/dyn_flow_file.py --linker "$linker"
    python3 verification/dyn_flow_input.py --linker "$linker"
    python3 verification/dyn_index_native.py --linker "$linker"
    python3 verification/dyn_plt_x86.py --linker "$linker"
    python3 verification/dyn_plt_extra.py --linker "$linker"
    python3 verification/dyn_plt_arch.py --linker "$linker"
    python3 verification/dyn_tls_layout.py --linker "$linker"
    python3 verification/dyn_select_native.py --linker "$linker"
    python3 verification/dyn_archive.py --linker "$linker"
    python3 verification/dyn_gc.py --linker "$linker"
    python3 verification/dyn_place.py --linker "$linker"
    python3 verification/dyn_merge_native.py --linker "$linker"
    python3 verification/dyn_order_native.py --linker "$linker"
    python3 verification/dyn_backend.py --linker "$linker"
    python3 verification/dyn_gc_comdat.py --linker "$linker"
    python3 verification/dyn_place_script.py --linker "$linker"
    python3 verification/dyn_backend_auth.py --linker "$linker"
    python3 verification/dyn_export.py --linker "$linker"
    python3 verification/dyn_scratch.py --linker "$linker"
    python3 verification/dyn_thin.py --linker "$linker"
    python3 verification/dyn_restart.py --linker "$linker"
    wait "$shard"
    wait "$links"
    python3 verification/dyn_dso.py --linker "$linker"
    local special=()
    if [[ -n "${BALD_PORTABLE_SYSROOTS:-}" ]]; then
        special=(--qemu-dir "$BALD_PORTABLE_SYSROOTS/bin" --runtime-root "$BALD_PORTABLE_SYSROOTS/..")
        python3 verification/dyn_portable_live.py --linker "$linker" --sysroots "$BALD_PORTABLE_SYSROOTS" \
            --clang "$clang"
    fi
    if [[ -n "${BALD_GUEST_SYSROOTS:-}" ]]; then
        python3 verification/dyn_guest_mixed.py --linker "$linker" --sysroots "$BALD_GUEST_SYSROOTS" --clang "$clang"
        python3 verification/dyn_guest.py --linker "$linker" --sysroots "$BALD_GUEST_SYSROOTS" \
            --clang "$clang"
    fi
    if [[ -n "${BALD_GUEST_RTLD:-}" ]]; then
        python3 verification/dyn_guest_rtld.py --linker "$linker" --sysroots "${BALD_GUEST_SYSROOTS:?}" \
            --rtld "$BALD_GUEST_RTLD" --clang "$clang"
        python3 verification/dyn_parity_live.py --linker "$linker" --sysroots "$BALD_GUEST_SYSROOTS" \
            --rtld "$BALD_GUEST_RTLD" --clang "$clang"
    elif [[ -n "${BALD_PORTABLE_SYSROOTS:-}" ]]; then
        python3 verification/dyn_parity_live.py --linker "$linker" --sysroots "$BALD_PORTABLE_SYSROOTS" --clang "$clang"
    fi
    python3 verification/dyn_special.py --linker "$linker" "${special[@]}"
    python3 verification/dyn_cross.py --linker "$linker" "${cross[@]}"
}

if [[ "${1:-}" == --dynamic ]]; then
    (
        cd verification
        compile_modules RelrCodec RelrHistory RelrScan RelrRefinement RelrDecisions RelrStoreCore RelrStoreReads RelrStore RelrMapping \
            RelrMixed RelrElf RelrChecked
    )
    prepare_mir
    check_dynamic_mir
    check_dynamic_images
    exit 0
fi

# The proof modules and Rust MIR build have independent inputs. Join
# before the first Lean replay, which imports the compiled modules.
(
    cd verification
    replays=()
    if [[ "${1:-}" == --images ]]; then
        replays=(--exe RelrImages --exe RelrRawCheck --exe LinkInputsReplay --exe LinkClosureReplay --exe LinkReplay)
    fi
    compile_modules "${replays[@]}" RelrCodec RelrHistory RelrScan RelrRefinement RelrDecisions RelrOrder \
        RelrConvergence RelrStoreCore RelrStoreReads RelrStore RelrMapping RelrFileHistory RelrMappedHistory RelrDirectory RelrEndToEnd \
        RelrMixed RelrElf RelrChecked RelrComparison RelrCorpus RelrObjects \
        RelrRaw RelrRawHistory RelrRawTrace RelrRawReuse RelrRawEpoch \
        RelrDualCodec RelrDualDisk RelrDualHistory RelrDualLoad RelrDual RelrDualWriter \
        RelrDualCompact RelrSparseBytes RelrDualScatter RelrDualInPlace RelrDualStrategy \
        RelrParsed RelrParsedHistory RelrParsedDual \
        RelrDecodeBounds RelrRustDecodeMir RelrRustDecode RelrRustDecodeTablesMir RelrRustDecodeTables \
        RelrOrderMir RelrOrderMirProof RelrOrderMirWire \
        RelrRustDecodeImageMir RelrRustDecodeImage RelrParsedRecords RelrRustDecodeRestore \
        RelrRustEncodeMir RelrRustEncode RelrRustSettleMir RelrRustSettle RelrRustEmitMir RelrRustEmit \
        RelrSparseIndices RelrSparsePlan RelrSparseMir RelrSparse RelrSparseOrder \
        RelrRustEditMir RelrRustEdit RelrValidateMir RelrValidateEdit RelrRustHistory RelrOrderMirHistory RelrDualRust RelrParsedRestart RelrParsedTags RelrReaderSpec RelrRustDecodeRestart \
        RelrObservations RelrPipeline RelrImageAudit \
        RelrColdRanges RelrColdRun RelrCold RelrColdUnpack RelrColdTables RelrColdParse \
        RelrSourceEdit RelrSourceEditDelta RelrSourceEditOptimal \
        RelrPlannerMir RelrPlannerSpans RelrPlanner \
        RelrRevision RelrRevisionPlan RelrRevisionHistory RelrRevisionProof \
        RelrRevisionStore RelrRevisionLoader RelrRevisionExecute RelrRevisionRollback RelrPlannerSources \
        LinkResolve LinkResolveArchive LinkResolveCorrect LinkResolveSections LinkResolveVisibility \
        LinkResolveContract LinkResolveExamples LinkLayout LinkLayoutClosure LinkLayoutThunk \
        LinkPlan LinkHistory LinkResolveTargets LinkObjects LinkAudit LinkForward LinkCertificate \
        LinkAr LinkConfig LinkInvocation LinkInputs LinkDependencies LinkSnapshot LinkDiscovery LinkPlacement LinkFold LinkUnwind \
        LinkBindingMir LinkBinding LinkRepairMir LinkRepair LinkBindingRepair \
        LinkComdatMir LinkComdat LinkClosureMir LinkClosure \
        LinkAdoptionMir LinkAdoption LinkPrefilterMir LinkPrefilter LinkAllocationMir LinkAllocation \
        LinkDriver LinkProduction \
        LinkDispatchMir LinkDispatch LinkDispatchGraph LinkDispatchSites \
        LinkTransactionMir LinkTransactionSites LinkTransaction LinkRollbackMir LinkRollback LinkMappedMir LinkPartialMir LinkPartial \
        LinkPipeline LinkObserved LinkCacheWireMir LinkCacheWire LinkHistoryAudit
) &
modules=$!
prepare_mir
for crate in fast-relink elf-relink elf-driver native-runtime link-outcome output-io \
        fast-relink-commit input-cache-store input-cache-format input-cache-io; do
    python3 verification/proof_mir.py "bald-$crate" "$out/$crate.mir"
done
for crate in elf image relr tables spans plan; do
    python3 verification/proof_mir.py "bald-elf-replace-$crate" "$out/$crate.mir"
done
python3 verification/proof_mir.py bald-elf-replace "$out/replace.mir"
wait "$modules"
# Read the completed MIR and Lean modules in independent groups.
# The mutation probes and the codec examples use private outputs.
check_dynamic_mir &
dynamic_mir=$!
(
    rustc --edition=2024 --crate-name bald_performance_policy --crate-type=lib \
        crates/bald-performance-policy/src/lib.rs -o "$out/libbald_performance_policy.rlib"
    rustc --edition=2024 verification/link_adoption_probe.rs \
        --extern "bald_performance_policy=$out/libbald_performance_policy.rlib" -o "$out/budget"
    "$out/budget" | lean -DwarningAsError=true --run verification/LinkAdoptionReplay.lean
    python3 verification/link_prefilter_mir.py
    python3 verification/link_comdat_mir.py --check
    lean -DwarningAsError=true --run verification/LinkDispatchGraphReplay.lean "$out"
    python3 verification/link_cache_wire_mir.py --check
    python3 verification/link_binding.py
    python3 verification/link_repair_mir.py --check --mutations
    python3 verification/relr_planner_mir.py --spans "$out/spans.mir" --plan "$out/plan.mir" \
        --replace "$out/replace.mir" --tables "$out/tables.mir"
    python3 verification/link_allocation_mir.py --spans "$out/spans.mir" --plan "$out/plan.mir"
) &
link_mir=$!
(
    rustc --crate-name bald_elf_relr --edition=2021 --crate-type=rlib crates/bald-elf-relr/src/lib.rs --out-dir "$out"
    rustc --edition=2021 verification/relr_cases.rs --extern bald_elf_relr="$out/libbald_elf_relr.rlib" -o "$out/cases"
    "$out/cases" | lean -DwarningAsError=true --run verification/RelrCheck.lean
) &
codec=$!
python3 verification/relr_validate.py --elf "$out/elf.mir" --mir "$out/relr.mir" --check --mutations
python3 verification/relr_decode_image.py --elf "$out/elf.mir" --image "$out/image.mir" --check --mutations
python3 verification/relr_decode_mir.py --mir "$out/relr.mir" --check --mutations
python3 verification/relr_decode_tables.py --mir "$out/relr.mir" --check --mutations
python3 verification/relr_edit_mir.py --mir "$out/relr.mir" --check
python3 verification/relr_order_mir.py --tables "$out/tables.mir" --elf "$out/elf.mir" --check
python3 verification/relr_sparse_mir.py --mir "$out/tables.mir" --check
python3 verification/relr_encode_mir.py --check
python3 verification/relr_settle_mir.py --check
python3 verification/relr_emit_mir.py --check
wait "$dynamic_mir"
wait "$link_mir"
wait "$codec"
# The trace records the actual section writer, settlement and rewrite
# outcomes. Lean advances its own state from the requests alone.
RELR_TRACE="$out/trace" RELR_WRITES="$out/writes" RELR_FILE_HISTORY="$out/file-history" \
    cargo test --locked -p bald-output-dyn-relocs --test relr_trace --test relr_writes \
    --test relr_file_history -- --ignored
cargo test --locked -p bald-output-dyn-relocs --test relr_publication
cargo test --locked -p bald-elf-replace-tables --lib
# The dual-codec examples have no trace inputs and take about as long
# as the other five replays combined.
lean -DwarningAsError=true --run verification/RelrDualExamples.lean &
dual=$!
lean -DwarningAsError=true --run verification/RelrTrace.lean < "$out/trace"
lean -DwarningAsError=true --run verification/RelrWrites.lean < "$out/writes"
lean -DwarningAsError=true --run verification/RelrFileReplay.lean < "$out/file-history"
lean -DwarningAsError=true --run verification/RelrSourceEditExamples.lean
lean -DwarningAsError=true --run verification/LinkLayoutExamples.lean
wait "$dual"

# Linux x86-64 integration. Build the exact linker under test. Run the
# freestanding PIE fixtures only on a filesystem supporting write leases.
if [[ "${1:-}" == --images ]]; then
    cargo test --locked -p bald-input-cache-store --test cache_wire
    check_dynamic_images
    linker="${CARGO_TARGET_DIR:-target}/debug/bald-elf"
    # The image corpora use their own directories and only need the built linker.
    (
        for corpus in full stress; do
            dir="$out/$corpus"
            mkdir "$dir"
            states=38
            args=()
            if [[ $corpus == stress ]]; then
                states=6
                args=(--quick --stress)
            fi
            python3 verification/relr_images.py --linker "$linker" --out "$dir/images" "${args[@]}" \
                --gnu-manifest "$dir/gnu64" --gnu32-manifest "$dir/gnu32" \
                --elf32-manifest "$dir/elf32" > "$dir/elf64"
            for width in 32 64; do
                "$out/RelrImages" \
                    "$states" "$dir/elf$width" "$dir/gnu$width"
            done
        done
        python3 verification/relr_corpus.py --linker "$linker"
        python3 verification/relr_raw_corpus.py --linker "$linker"
        python3 verification/relr_corrupt.py "$out/full/elf64" "$out/full/elf32"
    ) &
    images=$!
    lean -DwarningAsError=true --run verification/LinkResolveNative.lean |
        python3 verification/link_resolve_cases.py --linker "$linker"
    python3 verification/link_history.py --linker "$linker" --lean --manifest "$out/links"
    # Both consumers read the completed history and work in private directories.
    python3 verification/link_driver.py --linker "$linker" "$out/links" &
    driver=$!
    python3 verification/link_observed.py --linker "$linker" --baseline "$out/links" &
    observed=$!
    python3 verification/link_inputs.py "$out/links"
    python3 verification/link_discovery.py --linker "$linker" "$out/links"
    python3 verification/link_closure.py --manifest "$out/links"
    python3 verification/link_transaction.py --linker "$linker"
    "$out/LinkReplay" < "$out/links"
    python3 verification/link_rollback.py
    python3 verification/link_partial.py --linker "$linker"
    python3 verification/link_prefilter.py
    wait "$driver"
    wait "$observed"
    wait "$images"
fi
