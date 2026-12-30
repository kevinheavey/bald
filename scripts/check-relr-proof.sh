#!/usr/bin/env bash
# The pinned Lean compiler with its bundled standard library, plus the workspace Rust compiler.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-}
# The linkers for the other formats share no build products with ELF.
# Arguments choose some of them.
if [[ "$mode" == --formats ]]; then
    shift
    exec python3 scripts/check-lean-formats.py "${@/#/--format=}"
fi
# Programs for other machines need their cross compilers and QEMU.
if [[ $# == 1 && "$mode" == --machines ]]; then
    exec python3 scripts/check-lean-machines.py
fi
if (( $# > 1 )) || [[ -n "$mode" && "$mode" != --images && "$mode" != --static && "$mode" != --dynamic ]]; then
    echo "usage: $0 [--images|--static|--dynamic|--formats [pe|wasm|macho]...|--machines]" >&2
    exit 2
fi
# Image checks run thousands of links. Collect orphaned linker children
# even in containers whose PID 1 does not wait for them.
if [[ -n "$mode" && "$OSTYPE" == linux* && "${BALD_TEST_SUBREAPER:-}" != 1 ]]; then
    exec python3 scripts/test-subreaper.py bash scripts/check-relr-proof.sh "$@"
fi
scripts/check-lean-version.sh
# Keep a partial run visible when external artifacts have not been supplied.
sources=(BALD_LINUX_BINFMT BALD_GLIBC_TLS_SOURCE BALD_GLIBC_WAIT_SOURCE)
if [[ -n "$mode" ]]; then
    sources+=(BALD_GLIBC_LOADER BALD_PORTABLE_SYSROOTS BALD_CROSS_SYSROOTS
              BALD_GUEST_SYSROOTS BALD_GUEST_RTLD)
fi
for var in "${sources[@]}"; do
    if [[ -z "${!var:-}" ]]; then
        echo "Optional input unset ($var)" >&2
    fi
done

out=$(mktemp -d)
# Join outstanding checks even on an early exit, before removing their inputs.
trap 'wait; rm -r -- "$out"' EXIT
export LEAN_PATH="$out"

# Some probes run outside the checkout, beyond the reach of elan's project pin.
# Lean's own Clang stays out: it knows only x86 and has no headers, and leanc
# finds it without PATH. Its LLD stays out too, because it cannot write zstd: the
# probes get the reference LLD.
lean_bin=$(lean --print-prefix)/bin
mkdir "$out/commands"
for command in "$lean_bin"/*; do
    [[ ${command##*/} == @(clang|ld.lld) ]] || ln -s "$command" "$out/commands/"
done
ln -s "$(cd scripts && python3 -c 'from reference_lld import reference_lld_dir; print(reference_lld_dir() / "ld.lld")')" "$out/commands/"
path=:$PATH:
path=${path//":$lean_bin:"/:}
path=${path#:}
export PATH="$out/commands:${path%:}"
# Not every test uses these helpers, which stop if ld.bfd or ld.lld is another linker.
python3 verification/link_reference_tools.py

dynamic_replays=()
if [[ $mode == --images || $mode == --dynamic ]]; then
    dynamic_replays=(
        --exe LinkGuardDynamicReplay --exe LinkHistoryClientsReplay
        --exe LinkReferenceLinker --exe LinkReferenceCompare --exe SystemLinkRunMain --exe SystemLinkUnwindMain --exe SystemLinkCompareDebugMain --exe SystemLinkThreadMain --exe LinkReferenceCaptureMain --exe ShortMain --exe ShortVerdictMain --exe ShortAgreeMain
        --exe LinkReferenceSystemGraphMain --exe SystemLinkMeaningMain --exe LibraryStageMain --exe TablesStageMain --exe SlotStageMain --exe ImageStageMain --exe ContentsStageMain --exe SelectionStageMain --exe ExcusedMain --exe UnwindStageMain --exe ArgumentStageMain --exe LinkReferenceCoveredMain --exe CppDemangleMain
        --exe DynLinkReplay --exe DynDemandReplay --exe DynInvocationReplay --exe DynProofReplay
        --exe DynPublishReplay --exe DynRootsReplay --exe DynShardReplay --exe DynTlsUseReplay
        --exe DynGcReplay --exe DynGcComdatReplay --exe DynArchiveReplay --exe DynScriptReplay
        --exe DynVariantTlsReplay --exe DynVariantPltReplay
        --exe DynMirReplay --exe DynPlaceReplay --exe DynPlaceScriptReplay --exe DynMergeReplay
        --exe DynOrderReplay --exe DynWireReplay --exe DynHeadersReplay --exe DynBackendReplay
        --exe DynRuntimeReplay --exe DynMachineReplay --exe DynGlibcReplay --exe DynDtvReplay --exe DynTlsReplay
        --exe DynCopyReplay --exe DynParityReplay --exe DynPortableReplay --exe DynDsoReplay
        --exe DynAbiReplay --exe DynHashReplay --exe DynLifecycleReplay --exe DynNamespaceReplay --exe DynFlowInputReplay --exe DynThinReplay
    )
fi

# The checks spend most of their time in these executables. Optimized ones run
# several times faster, which repays the extra minutes of Clang.
compile_modules() {
    # Static replays still pull in their transitive dynamic imports and
    # the combined history audit. The dynamic job checks the remaining roots.
    if [[ $mode == --static ]]; then
        python3 ../scripts/compile-lean.py --deps --opt 1 "$@"
        return
    fi
    python3 ../scripts/compile-lean.py --deps --opt 1 "${dynamic_replays[@]}" "$@" \
        RelrDynamic RelrDynamicElf DynDirectory DynDependencies \
        DynHash DynGnuTable DynSysvTable DynVersionTypes DynVersion DynResolve DynTargets DynAbi DynApply DynObject DynGroup \
        DynLookup DynContract DynLoaded DynLazy DynLazyGroup DynLifecycle DynTls DynTlsElf \
        DynIfunc DynIfuncElf IfuncCanonicalCases IfuncClaim DynCopy DynMixed DynMixedElf \
        DynSearch DynSearchVerify DynIncremental DynIncrementalPhysical DynWriterMir DynWriter \
        DynLayoutMir DynLayout DynLayoutWriter DynEncodeMir DynEncode DynIncrementalBare \
        DynImportsMir DynImports DynRuntime DynRuntimeElf DynRuntimeEffects DynRuntimeTls \
        DynLifetime DynLifetimeRuntime DynDtv DynDtvRuntime \
        DynConcurrent DynConcurrentRuntime DynConcurrentGroup DynPortable DynSpecial \
        DynSpecialGroup DynEmitMir DynEmit DynEmitRuntime \
        DynKernelBase DynKernelC DynKernel DynKernelGroup DynAlloc \
        DynParity DynParityGroup DynParityProof DynMachine DynMachineRun DynMachineEager DynMachineThreads \
        DynUnified DynUnifiedAlloc DynUnifiedElf DynGlibcCode DynGlibcImage DynGlibc \
        DynGlibcLookup DynFutex DynFlowMir DynFlow RelrByteStore DynFlowFile DynFlowInput \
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
        LinkReferenceAssertionProofs \
        DynRoots DynRootsGc \
        DynScanMir DynScan DynScanInput DynScanSynthetic DynScanFlow DynScanImage \
        DynVariantTls DynVariantImage DynVariantPlt \
        DynShardMir DynShard DynShardPool DynProbe DynFastProbe DynProbeBits DynPhysicalProbe DynDsoPolicy \
        DynCheck DynAuditAll LinkHistoryPlannedGuard \
        DirectInputOrderTests PatchFieldControls \
        DriverExtentExamples DriverThreadsExamples DriverOpenStatic DriverOpenStaticWitness StaticNoDynamicTests TraceCoverageWitness \
        DriverMarksCases DriverWritersStages DriverWritersExamples DriverFreshZerosExamples DriverResponseOrderExamples DriverJobJoinExamples DriverNoGrowthExamples DriverGNUPropertiesWitness DriverStaticProtectionTests DriverCtorOrderTests DriverLegacyWalkTests \
        DriverNoRoutinesTests DriverBssMemoryExamples DriverStaticNamedTests DriverNoResolversTests DriverEntrySymbolExamples DriverLldProfileExamples DriverLoadAlignWitness DriverNamedRangesExample DriverInputBoundsExamples DriverNoInterpreterLoader DriverNoInterpreterTests DriverNoBuildIdExamples DriverNoLibrariesTests DriverDuplicateRegular DriverWriterReplaysExamples DriverLastHintExamples DriverLoadPagesExamples DriverStrongHomeExamples \
        DriverBaseIndexExamples DriverBssEdgesExamples DriverFileNoFramesTests DriverMappedHeadersTests DriverRepeatedPathsExamples DriverStartupAppliedTests DriverWriterSeparationExamples DriverWrittenWordsTests DriverNoClonesExamples DriverWeakUseExamples DriverMissingStrongControls DriverNoSlotPCExamples DriverPCNumberExamples \
        DriverGnuDomainPositive DriverGnuDomainClash DriverStaticOpenFinishExample \
        DriverOwesJoinExamples \
        DriverJoinedLoadsExamples DriverMemoryImageTests \
        DriverStaticTableJoinTests \
        DriverGrowthChoiceExample DriverGrowthChoiceControls DriverNoLibChoiceTests DriverNoIdAtFinishReady DriverNoIdAtFinishExamples \
        DriverAuditWriterControls \
        DriverRouteFreshCases \
        DriverRouteLastControls \
        DriverAuditRefusalControl DriverHeaderLoadsTests DriverPlacedApartTests \
        ReaderFlagsExamples \
        DriverRetainRootsExamples \
        DriverAuditExcusedControls \
        DriverCopyGapsExamples \
        DriverNoChangeBytesTests DriverNoGotAliasExamples \
        DriverStartupWordsTests StartupTableExample DriverVisibilityFitControls SelectionVisibleExample \
        DriverReplayTailControls \
        DriverLayoutBundleControls \
        DriverDomainOpenControls DriverDomainNamesTests DriverBssBoundaryTests DriverDomainRelaControls DriverFinishTraceExample DriverStaticLateTests \
        DriverDomainSymbolKindsControls DriverRouteReadyControls DriverStripParityControls DriverDomainTotalsTests DriverExportFitControls DriverDomainMissingControls DriverLivePcWitnessControls DriverSlotTransportControls DriverTraceFlagsControls \
        DriverJobPairControls DriverTwicePairModel DriverBudgetPairControls DriverMissingPairDiagnostic \
        DriverAliasPairExample DriverEntryPairExamples DriverEntryPairOutput DriverExcusePair \
        DriverExcusePairControls DriverLoadPairExamples DriverLivePair DriverProtectPair \
        DriverProtectPairControls DriverCopyPairExamples DriverHomePairSelection DriverOpenPairControls \
        DriverInterpPairControls DriverNoGrowPairRoute DriverSignedDispControls DriverTracePairControls \
        DriverFeaturePairExample DriverStartArrayPairTests DriverStartArrayPairPositive DriverBuildIdPairExample DriverLatePairReplay DriverSlotPairControls \
        DriverDirectLibPairControls DriverRelaDestControls DriverBssPairGNU DriverBssPairWitness DriverExitPairControls DriverStripPair \
        DriverFramesPairExample DriverFramesPairControls \
        EmptyPatternsCases \
        VersionScriptCases \
        DriverPairDirectory DriverPairHeadersControls DriverPairHeadersReplay DriverScanSelectRows DriverTwiceBindStages DriverUseHome DriverNoExcuseAccept DriverPairAddresses DriverWriteJoinPair DriverOpenSelect DriverPairFinishStrip DriverPatchReadPair DriverPairClashDomainRoute DriverContentsOwes DriverDataSplitLayout DriverFinishComplete \
        DriverApartFaithReplay DriverLayoutOwes DriverMapFinishExample DriverNoUnwindHeaderExample DriverRouteGuardsExecution DriverTablesOwes DriverUnifiedScopeBinding DriverUnifiedScopeMeaning DriverDirectInputsControls DriverDiskStableControls DriverMarksFaith \
        DriverTraceOwesControl \
        DriverAppliedJobsExamples DriverDataPages \
        DriverDirectChoosePair DriverFieldRangeControls DriverGuardBoundCases DriverMissRefuseTracePair DriverPairRefuseTraceModel DriverRegularKeepPair \
        IncrementalElfFailureExamples \
        DriverStripClaims \
        DriverReadPagesPair DriverReadPagesTests \
        DriverRouteMixMeaning \
        DriverDualRejectScope \
        DriverProductionMissingPair \
        DriverOwesUnified \
        DriverDataWritten \
        DriverBindOrdinaryPair DriverProductionGuards DriverRawNoDynControls \
        DriverScopeDiskBinding DriverScopeDiskClaim DriverPairEquality \
        DriverDirectKnowsWitness DriverDecodedRangeControls \
        DriverReachedRouteModel DriverPlacedReachSplit DriverRawEligibilityControls DriverRawEligibilityOutcomes \
        DriverProductionRootGNU DriverProductionRootRows \
        DriverInputSchedulerTests IncrementalElfWritesStamp \
        DriverProductionObserveControls \
        IncrementalElfApplyCheck \
        DriverWriterShortcut DriverWriterShortcutCheck \
        DriverRefusalDirect DriverRefusalControls \
        DriverIdentifyCallWitness DriverNotePreparedWitness DriverPositiveExampleControls \
        LinkReferenceCommandProofs LinkReferenceLldEdgeExamples LinkReferenceInvocationExamples LinkReferenceSystemReaderExamples LinkReferenceSystemEquivalence ClaimStages DriverStages DriverFinish DriverFinishWitness JoinWitness DriverWitness DriverRouteEvidenceWitness DriverFreshExitsCases SystemExampleWitness SystemLinkMeaningScriptExample SystemImportMeans SystemImportSlots SystemExportMeans SystemLinkOpenedExample SystemExportSlots SystemClashMissing SystemClashTwice SystemLazyExampleClaim LinkResolveSearch SystemLoads SystemLoadsExample ContentsStage TablesStageProofs SystemLinkVersionBytes SystemLinkSymbolRows SystemLinkVersionChains SystemLinkHashTables SelectionStage SelectionOrder SectionNumbers UnwindStage UnwindDelivers UnwindDescribes UnwindWritten PltWritten UnwindRegistered UnwindLaid ArgumentStage ImageStageJoin ImageStageEdges ImageStageEdgesExample ImageStageProtected ImageStageProtectedExample ImageStageRoutines ImageStageRoutinesExample ImageStageFewer ImagePacking SectionCourse SystemLinkMachineProofs SystemLinkMemoryProofs SystemLinkAuditAll ShortAuditAll SectionMeans RelaxMeans ThreadRelax LoaderRows GotApart ObjectFeatures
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
    # The region and loader probes also run in dynamic-only mode.
    local packages=(bald-layout-script-regions bald-layout-dyn-loader "$@")
    BALD_MIR_PACKAGES="${packages[*]}" RUSTC_WRAPPER="$PWD/scripts/emit-proof-mir.sh" \
        cargo build --locked -p bald-elf --no-default-features
}

check_dynamic_mir() {
    python3 verification/dyn_writer_native.py
    cargo test --locked -p bald-layout-dyn-strings --lib version_probe
    python3 verification/dyn_requirements.py
    python3 verification/dyn_flow_native.py
    python3 verification/dyn_wire_native.py
    cargo test --locked -p bald-resolve-extract-drain --test equivalence
    python3 verification/dyn_region.py --check
    python3 verification/dyn_endian.py
    if [[ -n "${BALD_GLIBC_WAIT_SOURCE:-}" ]]; then
        python3 verification/dyn_futex.py "$BALD_GLIBC_WAIT_SOURCE"
    fi
    if [[ -n "${BALD_LINUX_BINFMT:-}" ]]; then
        python3 verification/dyn_kernel.py "$BALD_LINUX_BINFMT"
    fi
}

prepare_images() {
    local hooks=()
    if [[ $mode != --static ]]; then
        # image_stage.py reads the layouts that a build with the hooks for tests can write.
        hooks=(-p bald-elf-header-symbols --features bald-elf-header-symbols/layout-dump)
        # The native codecs of the default features would rebuild almost every crate.
        cargo build --locked -p bald-elf --no-default-features --features bald-elf/lto "${hooks[@]}"
        python3 verification/dyn_lto_native.py --linker "${CARGO_TARGET_DIR:-target}/debug/bald-elf"
        # The next build replaces this linker with one without LTO.
        python3 verification/system_link_compare_lto.py "$out/LinkReferenceLinker" \
            --bald "${CARGO_TARGET_DIR:-target}/debug/bald-elf" \
            --clang "${CLANG:-$(command -v clang-23 || command -v clang-22 || command -v clang)}"
    fi
    if [[ $mode != --static ]]; then
        cargo build --locked -p bald-validate-capture --example link_snapshot
    fi
    # Share this build's exact library paths with the dynamic and static probes.
    cargo build --locked -p bald-elf --no-default-features "${hooks[@]}" --message-format=json-render-diagnostics \
        > "$out/elf-artifacts.jsonl"
    export BALD_LEAN_BIN="$out"
    export BALD_ELF_ARTIFACTS="$out/elf-artifacts.jsonl"
}

# Run one independent shell command per input line, $1 at a time. Print each
# command's output in one piece with its duration. Fail if any command failed.
run_pool() {
    xargs -d '\n' -P "$1" -n 1 bash -c '
        start=$SECONDS status=0
        log=$(mktemp "$out/pool.XXXXXX")
        bash -euo pipefail -c "$1" > "$log" 2>&1 || status=$?
        { cat "$log"; echo "[$((SECONDS - start))s, exit $status]" $1; } | flock "$out/pool.lock" cat
        exit "$status"' _
}

# These checks run programs that both linkers wrote. Each has private fixtures
# and only reads the finished linkers and replays, so any order works. Start the
# longest first, so that none is left running alone.
check_dynamic_programs() {
    export out
    linker=$1 clang=$2 run_pool 4 <<'CHECKS'
    python3 verification/link_libc_rust_static.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/system_link_compare.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/system_link_compare_contract.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/system_link_compare_debug.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/system_link_meaning.py "$out/SystemLinkMeaningMain" --bald "$linker" --only start free provider traced
    python3 verification/system_link_dtpoff.py "$out/SystemLinkMeaningMain" "$linker"
    python3 verification/system_link_languages.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    cargo build --locked -p bald-dynamic --example show_library && python3 verification/library_stage.py "${CARGO_TARGET_DIR:-target}/debug/examples/show_library" "$out/LibraryStageMain"
    python3 verification/image_edges.py "$linker"
    python3 verification/image_stage.py "$out/ImageStageMain" "$linker"
    python3 verification/slot_stage.py "$out/SlotStageMain" --bald "$linker" --only free provider start-pie start-shared aimed
    python3 verification/ifunc_calls.py "$linker"
    python3 verification/excused_links.py "$out/ExcusedMain" "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/contents_stage.py "$out/ContentsStageMain" --bald "$linker" --only free provider start-pie start-shared aimed
    cargo build --locked -p bald-args --example show_options && python3 verification/argument_stage.py "${CARGO_TARGET_DIR:-target}/debug/examples/show_options" "$out/ArgumentStageMain" && python3 verification/system_link_modes.py "$out" "$linker" "${CARGO_TARGET_DIR:-target}/debug/examples/show_options"
    python3 verification/link_mode_differences.py "$out/LinkReferenceLinker" "$linker" "$(command -v ld.lld)"
    python3 verification/selection_stage.py "$out/SelectionStageMain" --bald "$linker" --only free provider start-pie start-shared aimed
    python3 verification/unwind_stage.py "$out/UnwindStageMain" --bald "$linker" --only sort-pie start-static start-pie start-shared aimed cxx-pie --random 60 --seed 2000000
    python3 verification/library_assertions.py "$out/LinkReferenceCompare" "$out/SystemLinkMeaningMain" "$linker"
    python3 verification/link_reference_invocation.py "$linker" "$out/LinkReferenceLinker"
    python3 verification/link_reference_covered.py "$out/LinkReferenceCoveredMain" --minimum 100
    python3 verification/link_reference_covered.py "$out/LinkReferenceCoveredMain" --dynamic --minimum 90
    python3 verification/system_link_meaning_random.py "$out/SystemLinkMeaningMain" --linker "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/system_link_meaning_random.py "$out/SystemLinkMeaningMain" --linker "$out/LinkReferenceLinker" --bald "$linker" --seed 3000000
    python3 verification/system_link_meaning_random.py "$out/SystemLinkMeaningMain" --linker "$out/LinkReferenceLinker" --bald "$linker" --seed 4000200
    python3 verification/system_link_meaning_random.py "$out/SystemLinkMeaningMain" --linker "$out/LinkReferenceLinker" --bald "$linker" --seed 5000000
    python3 verification/system_link_meaning_random.py "$out/SystemLinkMeaningMain" --linker "$out/LinkReferenceLinker" --bald "$linker" --seed 6000000
    python3 verification/tables_stage.py "$out/TablesStageMain" --bald "$linker"
    python3 verification/system_link_threads.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/system_link_compare_moved.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/system_link.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_project.py "$out/LinkReferenceLinker" --linker "$linker"
    python3 verification/link_reference_capture.py "$out/LinkReferenceCaptureMain" --bald "$linker" --snapshot "${CARGO_TARGET_DIR:-target}/debug/examples/link_snapshot"
    python3 verification/system_link_compare_static.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/short_program.py "$out/ShortMain" --linker bfd=ld.bfd --linker lld=ld.lld --linker "bald=$linker --flavor ld.bfd" --linker "lean=$out/LinkReferenceLinker" --part loader --part options --agree "$out/ShortAgreeMain"
    python3 verification/short_program.py "$out/ShortMain" --linker bfd=ld.bfd --linker lld=ld.lld --linker "bald=$linker --flavor ld.bfd" --linker "lean=$out/LinkReferenceLinker" --part languages --part faults --agree "$out/ShortAgreeMain"
    python3 verification/short_program.py "$out/ShortMain" --linker bfd=ld.bfd --linker lld=ld.lld --linker "bald=$linker --flavor ld.bfd" --linker "lean=$out/LinkReferenceLinker" --part bytes --part random --part lazy --part renamed
    python3 verification/short_program.py "$out/ShortMain" --linker bfd=ld.bfd --linker lld=ld.lld --linker "bald=$linker --flavor ld.bfd" --linker "lean=$out/LinkReferenceLinker" --part select --part c --part gc --part old --part threads --part pie --part bare --part cxx --part lld --part table --part proved --proved "$out/ShortVerdictMain" --agree "$out/ShortAgreeMain"
    cd verification && lean --run ClaimSize.lean ShortDynamic Short.CorrectOutput
    python3 verification/system_link_compare_damage.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/system_link_output.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/system_link_scripts.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_archives.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_publication.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_libc_routines.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_exceptions.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_reference_driver.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_libc_rust_archives.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/system_link_options.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/system_link_placed.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/cpp_demangle.py "$out/CppDemangleMain"
    python3 verification/system_link_reports.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_libc_virtual.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_tls_properties.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_guard.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_interop.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_tls_mixed.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/dyn_namespace.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_libc_callbacks.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_tls_owner.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_tls_scope.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_rust.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_runtime_archives.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_tls_unwind.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_repeated.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_ifunc.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/dyn_namespace_lookup.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_behind.py "$out/LinkReferenceLinker"
    python3 verification/link_libc_tls_relax.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_catch.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_host.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_weak.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_tls_library.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_tls_static.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/dyn_namespace_world.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_provider_calls.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_tls_providers.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_tls_imports.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_search.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_history.py "$out/LinkReferenceLinker" --linker "$linker"
    python3 verification/link_language_history.py "$out/LinkReferenceLinker" "$linker"
    python3 verification/link_dynamic_program.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_integration.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_needed.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_tls_private.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_tls_compare.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang" --loader "${BALD_GLIBC_LOADER:-/lib64/ld-linux-x86-64.so.2}"
    python3 verification/link_libc_rust_objects.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_gc.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/dyn_lifetime.py --linker "$linker"
    python3 verification/dyn_concurrent.py --linker "$linker"
    python3 verification/link_libc.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_libc_tls_compare.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_libc_throw.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_builtin.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_rtti.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_displaced.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_templates.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_objects.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_mixed_publication.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_chain.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_startup.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_writes.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_copy.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_patterns.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_tls_use.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_tls_public.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/dyn_native.py --linker "$linker"
    python3 verification/link_dynamic_flags.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_unique.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/dyn_namespace_unique.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/dyn_portable.py --linker "$linker"
    python3 verification/dyn_parity.py --linker "$linker"
    python3 verification/dyn_machine.py --linker "$linker"
    python3 verification/link_libc_tls_pointer.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_rust_thread.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/dyn_unified.py --linker "$linker"
    python3 verification/link_libc_unwind_compare.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_tls_objects.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_cxx.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_libc_exception_ptr.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_vmi.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_types.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_got.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_relr.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_hash.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_symbolic.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_gc.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/system_link_run.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/system_link_graph.py "$out/LinkReferenceSystemGraphMain" --linker "$linker"
    python3 verification/system_link_unwind.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_path.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_tls.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_tls_needed.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_tls_objects.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_tls_local.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_tls_callbacks.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_c.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_reference_unwind.py "$out/LinkReferenceLinker" --shared --bald "$linker"
    python3 verification/dyn_interposition.py --linker "$linker"
    python3 verification/dyn_lazy.py --linker "$linker"
    python3 verification/link_dynamic_common.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/dyn_copy.py --linker "$linker"
    python3 verification/dyn_runtime.py --linker "$linker"
    python3 verification/dyn_kernel_native.py --linker "$linker"
    python3 verification/link_libc_cfa.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/dyn_glibc.py --linker "$linker" ${BALD_GLIBC_LOADER:+--loader "$BALD_GLIBC_LOADER"}
    python3 verification/dyn_dtv.py --linker "$linker"
    if [[ -n "${CI:-}" || -e /usr/lib/elf_x86_64_efi.lds ]]; then python3 verification/system_link_efi.py "$out/LinkReferenceLinker" --bald "$linker"; else echo "Skipped the UEFI programs, which need the gnu-efi package"; fi
    python3 verification/link_libc_data_compare.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_libc_mixed.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_libc_cxx_objects.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_libc_exception_compare.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_libc_lifetime.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_once.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_libc_inline.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_repair.py "$out/LinkReferenceLinker"
    python3 verification/link_plt_history.py "$out/LinkReferenceLinker" --linker "$linker"
    python3 verification/link_dynamic.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_code.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_scope.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_pointers.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_exit.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_relro.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_local.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_visibility.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_arrays.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_versions.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_script.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_tls_indirect.py "$out/LinkReferenceLinker" --bald "$linker" --clang "$clang"
    python3 verification/link_dynamic_app.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/relr_dynamic.py --linker "$linker"
    python3 verification/dyn_hash_native.py --linker "$linker"
    python3 verification/dyn_search.py --linker "$linker"
    python3 verification/link_dynamic_admission.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/link_dynamic_soname.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/dyn_lifecycle.py --linker "$linker"
    python3 verification/dyn_ifunc.py --linker "$linker"
    python3 verification/dyn_incremental.py --linker "$linker"
    python3 verification/dyn_alloc.py --linker "$linker" ${BALD_GLIBC_TLS_SOURCE:+--source "$BALD_GLIBC_TLS_SOURCE"}
    python3 verification/link_rust_personality.py "$out/LinkReferenceLinker" --bald "$linker"
    python3 verification/dyn_dtv.py --reference "$out/LinkReferenceLinker"
    python3 verification/dyn_version_native.py --linker "$linker" --reference "$out/LinkReferenceLinker"
    python3 verification/dyn_abi.py --linker "$linker"
    python3 verification/dyn_tls.py --linker "$linker"
    python3 verification/dyn_tls.py --reference "$out/LinkReferenceLinker"
    python3 verification/dyn_mixed.py --linker "$linker"
CHECKS
}

check_dynamic_images() {
    local cross=()
    local clang
    clang="${CLANG:-$(command -v clang-23 || command -v clang-22 || command -v clang)}"
    if [[ -n "${BALD_CROSS_SYSROOTS:-}" ]]; then
        cross=(--sysroots "$BALD_CROSS_SYSROOTS")
    fi
    local linker="${CARGO_TARGET_DIR:-target}/debug/bald-elf"
    check_dynamic_programs "$linker" "$clang"
    # The reference linker reuses the production libraries outside
    # the changed table's dependency chain. Keep each group's rebuilt
    # crates and fixtures in private directories.
    local shard links
    (
        python3 verification/dyn_shard_native.py --linker "$linker" --build-exact
        python3 verification/dyn_tls_use.py --linker "$linker"
        python3 verification/dyn_headers_native.py --linker "$linker"
        python3 verification/dyn_publish.py --linker "$linker"
        python3 verification/dyn_roots.py --linker "$linker"
        python3 verification/dyn_emit_native.py --linker "$linker"
        python3 verification/dyn_flow_file.py --linker "$linker"
        python3 verification/dyn_flow_input.py --linker "$linker"
    ) &
    shard=$!
    (
        python3 verification/dyn_link.py --linker "$linker"
        python3 verification/dyn_demand.py --linker "$linker"
        python3 verification/dyn_proof.py --linker "$linker"
        python3 verification/dyn_mir.py --linker "$linker"
        python3 verification/dyn_script_native.py --linker "$linker"
        python3 verification/dyn_region.py --linker "$linker"
        python3 verification/dyn_scan_native.py --linker "$linker"
        python3 verification/dyn_variant.py --linker "$linker"
        python3 verification/dyn_index_native.py --linker "$linker"
        python3 verification/dyn_plt_x86_native.py --linker "$linker"
        python3 verification/dyn_plt_extra.py --linker "$linker"
        python3 verification/dyn_plt_arch_native.py --linker "$linker"
    ) &
    links=$!
    python3 verification/dyn_tls_layout_native.py --linker "$linker"
    python3 verification/dyn_select_native.py --linker "$linker"
    python3 verification/dyn_archive_native.py --linker "$linker"
    python3 verification/dyn_gc.py --linker "$linker"
    python3 verification/dyn_place_native.py --linker "$linker"
    python3 verification/dyn_merge_native.py --linker "$linker"
    python3 verification/dyn_order_native.py --linker "$linker"
    python3 verification/dyn_backend_native.py --linker "$linker"
    python3 verification/dyn_gc_comdat.py --linker "$linker"
    python3 verification/dyn_place_script_native.py --linker "$linker"
    python3 verification/dyn_backend_auth_native.py --linker "$linker"
    python3 verification/dyn_export.py --linker "$linker"
    python3 verification/dyn_scratch_native.py --linker "$linker"
    python3 verification/dyn_thin.py --linker "$linker"
    python3 verification/dyn_restart_native.py --linker "$linker"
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

if [[ "$mode" == --dynamic ]]; then
    (
        cd verification
        compile_modules RelrCodec RelrHistory RelrScan RelrRefinement RelrDecisions RelrStoreCore RelrStoreReads RelrStore RelrMapping \
            RelrMixed RelrElf RelrChecked
    ) &
    modules=$!
    prepare_mir
    wait "$modules"
    check_dynamic_mir
    prepare_images
    check_dynamic_images
    exit 0
fi

# The proof modules and Rust MIR build have independent inputs. Join
# before the first Lean replay, which imports the compiled modules.
(
    cd verification
    replays=()
    if [[ -n "$mode" ]]; then
        replays=(--exe RelrImages --exe RelrRawCheck --exe LinkInputsReplay
                 --exe LinkClosureReplay --exe LinkDemandReplay --exe LinkReplay --exe LinkObservedReplay
                 --exe LinkRetainedReplay --exe LinkGuardReplay --exe LinkGuardRuntimeReplay
                 --exe LinkParallelReplay --exe LinkPatchReceiptReplay --exe LinkPatchForecast --exe LinkPatchBulk
                 --exe LinkHistoryArchReplay --exe LinkHistoryFrameReplay
                 --exe LinkReferenceMain --exe LinkReferenceMalformedMain --exe LinkReferenceLinker --exe LinkReferenceCompare --exe LinkReferenceExtendedOutput --exe LinkCfaReplay)
    fi
    compile_modules "${replays[@]}" RelrCodec RelrHistory RelrPublished RelrScan RelrRefinement RelrDecisions RelrOrder \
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
        LinkResolve LinkResolveArchive LinkResolveOrder LinkResolveAgreed LinkResolveArchives LinkResolveContest LinkResolveClaims LinkResolveReplay LinkResolveIdle LinkResolveAlike LinkResolveValues LinkReferenceRenumber LinkResolveCorrect LinkResolveSections LinkResolveVisibility \
        LinkResolveContract LinkResolveExamples LinkLayoutCore LinkLayout LinkLayoutClosure LinkLayoutThunk \
        LinkPlan LinkHistory LinkResolveTargets LinkObjects LinkAudit LinkForward LinkCertificate \
        LinkReference LinkReferenceNames LinkReferenceLayout LinkReferenceStore LinkReferenceElf LinkReferenceBuild \
        LinkReferenceLoad LinkReferenceInput LinkReferenceAgreement LinkReferenceSpec LinkReferenceRuntime LinkReferenceProofs \
        LinkAr LinkConfig LinkInvocation LinkInputs LinkDependencies LinkSnapshot LinkDiscovery LinkPlacement LinkFold LinkUnwind \
        LinkBindingMir LinkBinding LinkRepairMir LinkRepair LinkBindingRepair \
        LinkComdatMir LinkComdat LinkClosureMir LinkClosure \
        LinkAdoptionMir LinkAdoption LinkPrefilterMir LinkPrefilter LinkAllocationMir LinkAllocation \
        LinkCoverage LinkRoundEvidence LinkReaders LinkDemandMir LinkDemand LinkDemandSize LinkDemandSparse \
        LinkDemandHistory LinkDemandCache LinkDemandProgress LinkDemandCertificate LinkDemandRetry \
        LinkDemandObjects LinkDemandRoutes LinkDemandCompare LinkDemandSource \
        LinkDemandRowsMir LinkDemandRows LinkDemandVisibility LinkDemandAudit \
        LinkDriver LinkProduction \
        LinkDispatchMir LinkDispatch \
        LinkTransactionMir LinkTransaction LinkRollbackMir LinkRollback LinkMappedMir LinkPartialMir LinkPartial \
        LinkPipeline LinkObserved LinkCacheWireMir LinkCacheWire LinkHistoryAudit LinkHistoryProofs LinkDeltaFrontendProofs \
        LinkPatchProofs LinkHistoryNativeProofs LinkRetainedProofs LinkGuardProofs LinkGuardRuntimeProofs \
        LinkHistoryArchProofs LinkHistoryFrameProofs LinkHistoryAuditAll
) &
modules=$!
relr_crates=(elf relr)
prepare_mir "${relr_crates[@]/#/bald-elf-replace-}"
{
    for crate in "${relr_crates[@]}"; do
        printf '%s\0%s\0' "bald-elf-replace-$crate" "$out/$crate.mir"
    done
} | xargs -0 -n2 -P4 python3 verification/proof_mir.py
# Name the same packages in every Cargo command. Features are unified over the
# selected packages, so naming fewer would rebuild their dependencies.
relr_packages=(-p bald-output-dyn-relocs -p bald-elf-replace-tables)
relr_tests=(--lib --test relr_trace --test relr_writes --test relr_file_history --test relr_publication)
if [[ -n "$mode" ]]; then
    relr_packages+=(-p bald-input-cache-store)
    relr_tests+=(--test cache_wire)
fi
cargo test --locked --no-run "${relr_packages[@]}" "${relr_tests[@]}"
# The trace records the actual section writer, settlement and rewrite
# outcomes. Lean advances its own state from the requests alone.
RELR_TRACE="$out/trace" RELR_WRITES="$out/writes" RELR_FILE_HISTORY="$out/file-history" \
    cargo test --locked "${relr_packages[@]}" --test relr_trace --test relr_writes \
    --test relr_file_history -- --ignored
cargo test --locked "${relr_packages[@]}" "${relr_tests[@]}"
wait "$modules"
# Read the completed MIR and Lean modules in independent groups.
# The mutation probes and the codec examples use private outputs.
if [[ $mode != --static ]]; then
    check_dynamic_mir &
    dynamic_mir=$!
fi
(
    rustc --edition=2024 --crate-name bald_performance_policy --crate-type=lib \
        crates/bald-performance-policy/src/lib.rs -o "$out/libbald_performance_policy.rlib"
    rustc --edition=2024 verification/link_adoption_probe.rs \
        --extern "bald_performance_policy=$out/libbald_performance_policy.rlib" -o "$out/budget"
    "$out/budget" | lean -DwarningAsError=true --run verification/LinkAdoptionReplay.lean
    python3 verification/link_comdat.py
    python3 verification/link_binding.py
    python3 verification/ifunc_aliases.py
    python3 verification/link_repair.py
    scripts/check-link-allocation.sh
) &
link_mir=$!
(
    rustc --crate-name bald_elf_relr --edition=2021 --crate-type=rlib crates/bald-elf-relr/src/lib.rs --out-dir "$out"
    rustc --edition=2021 verification/relr_cases.rs --extern bald_elf_relr="$out/libbald_elf_relr.rlib" -o "$out/cases"
    "$out/cases" | lean -DwarningAsError=true --run verification/RelrCheck.lean
    # The publication traces are ready. Replay them alongside the native probes.
    lean -DwarningAsError=true --run verification/RelrDualExamples.lean
    lean -DwarningAsError=true --run verification/RelrTrace.lean < "$out/trace"
    lean -DwarningAsError=true --run verification/RelrWrites.lean < "$out/writes"
    lean -DwarningAsError=true --run verification/RelrFileReplay.lean < "$out/file-history"
    lean -DwarningAsError=true --run verification/RelrSourceEditExamples.lean
    lean -DwarningAsError=true --run verification/LinkLayoutExamples.lean
) &
codec=$!
# Check the claims and returned definitions of the actual planner against the Lean loop.
lean -DwarningAsError=true --run verification/PresentDefinitions.lean > "$out/present.lean.txt"
cargo test --locked -p bald-elf-replace-plan-definitions --test present -- --nocapture |
    grep '^present ' > "$out/present.rust.txt"
diff -u "$out/present.lean.txt" "$out/present.rust.txt"

text_check="$PWD/verification/RelrValidateText.lean"
(cd "$out" && lean -DwarningAsError=true "$text_check")
python3 verification/relr_native.py
if [[ $mode != --static ]]; then wait "$dynamic_mir"; fi
wait "$link_mir"
wait "$codec"

# These checks use private fixtures and read the same finished linker.
# Join the history consumers and image corpora even on early failure.
check_static_images() (
    trap wait EXIT
    local linker="${CARGO_TARGET_DIR:-target}/debug/bald-elf"
    # The image corpora, the history replays and the reference probes
    # each run in their own directories.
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
    check_static_histories "$linker" &
    histories=$!
    # Start the longest probes first, so that none is left running alone.
    export out linker reference_lld
    reference_lld=$(cd scripts && python3 -c 'from reference_lld import reference_lld_dir; print(reference_lld_dir() / "ld.lld")')
    export clang="${CLANG:-$(command -v clang-23 || command -v clang-22 || command -v clang)}"
    # The histories run one after another and finish last, so they go first.
    (renice -n 10 $BASHPID > /dev/null; run_pool 3) <<'CHECKS'
    python3 verification/link_reference.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_static_libc.py "$out/LinkReferenceMain" --bald "$linker" --clang "$clang"
    python3 verification/link_reference_malformed.py "$out/LinkReferenceMalformedMain" --bald "$linker" --lld "$reference_lld"
    python3 verification/link_reference_layout.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_arch.py "$out/LinkReferenceMain" --bald "$linker" --lld "$reference_lld"
    python3 verification/link_partial.py --linker "$linker"
    python3 verification/link_retained_history.py --linker "$linker"
    python3 verification/patched_link.py --linker "$linker"
    python3 verification/patched_record.py --linker "$linker"
    python3 verification/replaced_link.py --linker "$linker" --jobs 2
    python3 verification/link_freed.py --linker "$linker"
    python3 verification/link_transaction.py --linker "$linker"
    python3 verification/link_thin_history.py "$out/LinkReferenceMain" --linker "$linker"
    python3 verification/link_demand.py --linker "$linker"
    python3 verification/changed_names.py --linker "$linker"
    python3 verification/changed_copies.py --linker "$linker"
    python3 verification/changed_kinds.py --linker "$linker"
    python3 verification/changed_imports.py --linker "$linker"
    python3 verification/changed_long.py --linker "$linker"
    python3 verification/link_rollback.py
    python3 verification/link_prefilter.py
    lean -DwarningAsError=true --run verification/LinkResolveNative.lean | python3 verification/link_resolve_cases.py --linker "$linker"
    "$out/LinkReferenceExtendedOutput"
    python3 verification/link_static_repair.py "$out/LinkReferenceMain"
    python3 verification/link_output.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_relocatable.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_identical.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_pic.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_pic_large.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_pic_order.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_pic_notes.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_pic_rela.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_pic_languages.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_pic_arrays.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_pic_repair.py "$out/LinkReferenceMain"
    python3 verification/link_pic_alignment.py "$out/LinkReferenceMain"
    python3 verification/link_pic_script.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_pic_runtime.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_pic_tls.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_pic_codes.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_pic_audit.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_reference_tls.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_reference_unwind.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_reference_cfa.py "$out/LinkReferenceMain" --bald "$linker"
    python3 verification/link_reference_frame_audit.py "$out/LinkReferenceMain" --bald "$linker" --clang "$clang"
CHECKS
    wait "$histories"
    wait "$images"
)

check_static_histories() (
    trap wait EXIT
    local linker=$1
    python3 verification/link_history.py --linker "$linker" --lean --manifest "$out/links"
    # Both consumers read the completed history and work in private directories.
    python3 verification/link_driver.py --linker "$linker" "$out/links" &
    driver=$!
    python3 verification/link_observed.py --linker "$linker" --baseline "$out/links" --parallel &
    observed=$!
    python3 verification/link_inputs.py "$out/links"
    python3 verification/link_discovery.py --linker "$linker" "$out/links"
    python3 verification/link_closure.py --manifest "$out/links"
    wait "$driver"
    wait "$observed"
)

# Linux x86-64 integration. Build the exact linker under test. Run the
# freestanding PIE fixtures only on a filesystem supporting write leases.
if [[ -n "$mode" ]]; then
    prepare_images
    if [[ $mode == --static ]]; then
        check_static_images
    else
        check_static_images &
        static=$!
        check_dynamic_images
        wait "$static"
    fi
fi
