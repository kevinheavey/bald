#!/usr/bin/env bash
# Lean 4.12.0 with its bundled standard library, plus the workspace Rust compiler.
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )) || [[ -n "${1:-}" && "$1" != --images ]]; then
    echo "usage: $0 [--images]" >&2
    exit 2
fi
out=$(mktemp -d)
# Join outstanding checks even on an early exit, before removing their inputs.
trap 'wait; rm -r -- "$out"' EXIT
export LEAN_PATH="$out"
# The proof modules and Rust MIR build have independent inputs. Join
# before the first Lean replay, which imports the compiled modules.
(
    cd verification
    compile_modules() {
        local module
        for module in "$@"; do
            lean -DwarningAsError=true -o "$out/$module.olean" "$module.lean"
        done
    }
    compile_modules RelrCodec RelrHistory RelrScan RelrRefinement RelrDecisions RelrOrder \
        RelrConvergence RelrStore RelrMapping RelrFileHistory RelrMappedHistory RelrDirectory RelrEndToEnd \
        RelrMixed RelrElf RelrChecked RelrComparison RelrCorpus RelrObjects

    # The link proofs only import the common prefix above. Join both
    # chains before replay, including when a foreground proof fails.
    trap 'wait' EXIT
    compile_modules RelrRaw RelrRawHistory RelrRawTrace RelrRawReuse RelrRawEpoch \
        RelrDualCodec RelrDualDisk RelrDualHistory RelrDualLoad RelrDual RelrDualWriter \
        RelrDualCompact RelrDualScatter RelrDualInPlace RelrDualStrategy \
        RelrParsed RelrParsedHistory RelrParsedDual \
        RelrRustDecodeMir RelrRustDecode RelrRustDecodeTablesMir RelrRustDecodeTables \
        RelrOrderMir RelrOrderMirProof RelrOrderMirWire \
        RelrRustDecodeImageMir RelrRustDecodeImage RelrParsedRecords RelrRustDecodeRestore \
        RelrRustEncodeMir RelrRustEncode RelrRustSettleMir RelrRustSettle RelrRustEmitMir RelrRustEmit \
        RelrSparseMir RelrSparseIndices RelrSparse RelrSparseOrder \
        RelrRustEditMir RelrRustEdit RelrValidateMir RelrValidateEdit RelrRustHistory RelrOrderMirHistory RelrDualRust RelrParsedRestart RelrParsedTags RelrRustDecodeRestart \
        RelrObservations RelrPipeline RelrImageAudit \
        RelrColdRanges RelrColdRun RelrCold RelrColdUnpack RelrColdTables RelrColdParse \
        RelrSourceEdit RelrSourceEditDelta RelrSourceEditOptimal \
        RelrPlannerMir RelrPlannerSpans RelrPlanner \
        RelrRevision RelrRevisionPlan RelrRevisionHistory RelrRevisionProof \
        RelrRevisionStore RelrRevisionLoader RelrRevisionExecute RelrRevisionRollback RelrPlannerSources &
    relr=$!
    compile_modules LinkResolve LinkResolveArchive LinkResolveCorrect LinkResolveSections LinkResolveVisibility \
        LinkResolveContract LinkResolveExamples LinkLayout LinkLayoutClosure LinkLayoutThunk \
        LinkPlan LinkHistory LinkResolveTargets LinkObjects LinkAudit LinkForward LinkCertificate \
        LinkAr LinkConfig LinkInvocation LinkInputs LinkDependencies LinkSnapshot LinkDiscovery LinkPlacement LinkUnwind \
        LinkBindingMir LinkBinding LinkRepairMir LinkRepair LinkBindingRepair \
        LinkComdatMir LinkComdat LinkClosureMir LinkClosure \
        LinkAdoptionMir LinkAdoption LinkPrefilterMir LinkPrefilter LinkAllocationMir LinkAllocation \
        LinkDriver LinkProduction \
        LinkDispatchMir LinkDispatch LinkDispatchGraph LinkDispatchSites \
        LinkTransactionMir LinkTransaction LinkRollbackMir LinkRollback LinkPartialMir LinkPartial \
        LinkPipeline LinkObserved LinkCacheWireMir LinkCacheWire
    wait "$relr"
) &
modules=$!
# All generated inputs to the kernel must agree with the pinned compiler.
# Request a fresh MIR path each time, even with a warm Cargo target.
for crate in fast-relink elf-relink elf-driver native-runtime link-outcome output-io \
        fast-relink-commit input-cache-store input-cache-format input-cache-io; do
    cargo rustc --locked --lib -p "bald-$crate" -- --emit="mir=$out/$crate.mir"
done
wait "$modules"
python3 verification/link_dispatch.py "$out"
python3 verification/link_transaction_mir.py "$out"
python3 verification/link_partial_mir.py "$out/input-cache-io.mir"
python3 verification/link_rollback_mir.py
python3 verification/link_adoption_mir.py --check
python3 verification/link_prefilter_mir.py
python3 verification/link_comdat_mir.py --check
python3 verification/link_closure_mir.py
lean -DwarningAsError=true --run verification/LinkDispatchGraphReplay.lean "$out"
python3 verification/link_cache_wire_mir.py --check
python3 verification/link_binding_mir.py --check
python3 verification/link_repair_mir.py --check --mutations
for crate in elf image relr tables spans plan; do
    cargo rustc --locked --lib -p "bald-elf-replace-$crate" -- --emit="mir=$out/$crate.mir"
done
cargo rustc --locked --lib -p bald-elf-replace -- --emit="mir=$out/replace.mir"
python3 verification/relr_planner_mir.py --spans "$out/spans.mir" --plan "$out/plan.mir" \
    --replace "$out/replace.mir" --tables "$out/tables.mir"
python3 verification/link_allocation_mir.py --spans "$out/spans.mir" --plan "$out/plan.mir"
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
rustc --crate-name bald_elf_relr --edition=2021 --crate-type=rlib crates/bald-elf-relr/src/lib.rs --out-dir "$out"
rustc --edition=2021 verification/relr_cases.rs --extern bald_elf_relr="$out/libbald_elf_relr.rlib" -o "$out/cases"
"$out/cases" | lean -DwarningAsError=true --run verification/RelrCheck.lean
# The trace records the actual section writer, settlement and rewrite
# outcomes. Lean advances its own state from the requests alone.
RELR_TRACE="$out/trace" RELR_WRITES="$out/writes" RELR_FILE_HISTORY="$out/file-history" \
    cargo test --locked -p bald-output-dyn-relocs --test relr_trace --test relr_writes \
    --test relr_file_history -- --ignored
cargo test --locked -p bald-output-dyn-relocs --test relr_publication
cargo test --locked -p bald-elf-replace-tables --lib
lean -DwarningAsError=true --run verification/RelrTrace.lean < "$out/trace"
lean -DwarningAsError=true --run verification/RelrWrites.lean < "$out/writes"
lean -DwarningAsError=true --run verification/RelrFileReplay.lean < "$out/file-history"
lean -DwarningAsError=true --run verification/RelrDualExamples.lean
lean -DwarningAsError=true --run verification/RelrSourceEditExamples.lean

lean -DwarningAsError=true --run verification/LinkLayoutExamples.lean

# Linux x86-64 integration. Build the exact linker under test. Run the
# freestanding PIE fixtures only on a filesystem supporting write leases.
if [[ "${1:-}" == --images ]]; then
    cargo test --locked -p bald-input-cache-store --test cache_wire
    cargo build --locked -p bald-elf --no-default-features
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
                lean -DwarningAsError=true --run verification/RelrImages.lean \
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
    lean -DwarningAsError=true --run verification/LinkReplay.lean < "$out/links"
    python3 verification/link_rollback.py
    python3 verification/link_partial.py --linker "$linker"
    python3 verification/link_prefilter.py
    wait "$driver"
    wait "$observed"
    wait "$images"
fi
