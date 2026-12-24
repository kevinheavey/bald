#!/usr/bin/env bash
# Generate Lean from the workspace with the fork, then verify the contracts
# also used by the standalone Lean proofs and native replay probes.
set -euo pipefail
if (( $# != 1 )) && [[ $# != 2 || ( ${2-} != --cli && ${2-} != --control && ${2-} != --reference ) ]]; then
    echo "usage: $0 PATH_TO_BUILT_AENEAS_FORK [--cli|--control|--reference]" >&2
    exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
fork=$(cd "$1" && pwd)
pin=6cd9c977de6a47e323c668a3b16f111d05fad0c0
if [[ $(git -C "$fork" rev-parse HEAD) != "$pin" ||
      $(git -C "$fork/charon" rev-parse HEAD) != "$(tail -1 "$fork/charon-pin")" ]]; then
    echo "Expected kevinheavey/aeneas at $pin and its pinned Charon" >&2
    exit 1
fi
cd "$fork/backends/lean"
unset LEAN_PATH
"$root/scripts/check-lean-version.sh" "$PWD/lean-toolchain"
libs=$(lake env printenv LEAN_PATH)
lean="$(lean --print-prefix)/bin/lean"
# shellcheck source=scripts/aeneas-control.sh
source "$root/scripts/aeneas-control.sh"
control_environment
rustc -vV | grep -Fx 'host: x86_64-unknown-linux-gnu'
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd "$out"
export CARGO_TARGET_DIR="${AENEAS_CARGO_TARGET_DIR:-$out/cargo}"
v="$root/verification"
src="$v/aeneas"
aeneas="$fork/bin/aeneas"
charon="$fork/charon/bin/charon"
export LEAN_PATH="$out:$libs"
export lean
compile() {
    "$lean" -DwarningAsError=true -o "${1%.lean}.olean" "$1"
}
export -f compile

# Check the full emitted programs as well as their event languages. This
# catches e.g. a changed file offset at an otherwise identical call site.
# Run ULLBC extraction and control program compilation up front so Cargo builds
# shared workspace MIR in one parallel invocation and control.sha256 fails fast.
control_extract() {
    export LC_ALL=C
    control_programs "$root"
    sha256sum Control_bald_*.lean > control.sha256
    diff -u "$src/control/control.sha256" control.sha256 || renumber_hint
    local jobs=${LEAN_NUM_THREADS:-3}
    cp "$src/control/"*.lean .
    printf '%s\n' Control_bald_*.lean Observe.lean |
        xargs -P "$jobs" -n 1 bash -ec 'compile "$1"' _
}

control_restart_gates() {
    local modules=(DynRestartSource RestartGates)
    audit_modules RestartGates direct_eq compact_eq small_eq depth_eq permission_eq early_eq \
        lldReplay_eq gnuReplay_eq reverseLoad_eq provider_eq finish_eq
}

control_shard_guards() {
    local modules=(DynShardMir ShardGuards)
    audit_modules ShardGuards fast_eq exact_eq
    "$lean" -DwarningAsError=true --run ShardPaths.lean
}

# Share the record collector and caller with the fresh assignment proof.
# A focused reference run has no preceding control extraction.
global_record_inputs() {
    if [[ -f GlobalInvocation.olean ]]; then return 0; fi
    if [[ ! -f Control_bald_layout_assign.olean ]]; then
        local crate
        frontend --ullbc --dest "$out" -- --locked --no-default-features --lib \
            -p bald-layout-assign-symbols -p bald-layout-assign -p bald-performance-policy \
            -p bald-layout-assign-values
        for crate in bald-layout-assign-symbols bald-layout-assign bald-performance-policy; do
            control_program "$aeneas" "$src/control/global-records.txt" "$crate"
            compile "Control_${crate//-/_}.lean"
        done
        control_program "$aeneas" "$src/control/global-values.txt" bald-layout-assign-values
        compile Control_bald_layout_assign_values.lean
    fi
    cp "$src/control/"{Operands,GlobalRecordInputs,GlobalRecordMode,GlobalRecordCalls,GlobalRecordPolicy}.lean .
    cp "$src/control/"{ControlChunks,ControlContract,ControlProjection,ControlProgress}.lean .
    cp "$src/control/"{GlobalEffects,GlobalGraph,GlobalProof,GlobalProgress}.lean .
    cp "$src/control/"{GlobalOperands,GlobalSources,GlobalOverrides,GlobalFallbackInputs}.lean .
    cp "$src/control/"{GlobalBranches,GlobalFallbackGraph,GlobalFallback}.lean .
    cp "$src/control/"{GlobalSectionRoute,GlobalDynamicRoute,GlobalDefinitionRoutes}.lean .
    cp "$src/control/"{GlobalStored,GlobalAssigned,GlobalInvocation}.lean .
    local thm modules=(Operands GlobalRecordInputs GlobalRecordMode GlobalRecordCalls GlobalRecordPolicy
        ControlChunks ControlContract ControlProjection ControlProgress
        GlobalEffects GlobalGraph GlobalProof GlobalProgress
        GlobalOperands GlobalSources GlobalOverrides GlobalFallbackInputs
        GlobalBranches GlobalFallbackGraph GlobalFallback
        GlobalSectionRoute GlobalDynamicRoute GlobalDefinitionRoutes GlobalStored GlobalAssigned GlobalInvocation)
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' "${modules[@]/%/.lean}"; then
        echo "Unexpected declaration in the global record proofs" >&2
        exit 1
    fi
    # Several of these need about 4 GB, and the patch proofs may be running.
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs "$((jobs < 2 ? jobs : 2))" \
        --flag=-DwarningAsError=true "${modules[@]}" | tee global-records.log
    for thm in GlobalRecords.projected GlobalRecords.Mode.{projected,chosen} \
        GlobalEffects.{verified,replay,equivalent,run} \
        GlobalEffects.Inputs.{projected,supplied,computed,forwarded} \
        GlobalEffects.Fast.{projected,equivalent,traced_iff} \
        GlobalEffects.{traced_iff,stored,onlyWeak,Call.routed_iff,validated}; do
        grep -Fxq "'$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" global-records.log
    done
}

control_check() {
    global_record_inputs
    local jobs=${LEAN_NUM_THREADS:-3}
    # Link{Adoption,Comdat,Prefilter,Allocation}Mir were already compiled by
    # movement, selection, and allocation in the main wave.
    cp "$v"/Link{Dispatch,Transaction,Partial,Rollback,Mapped}Mir.lean .
    printf '%s\n' Link{Dispatch,Transaction,Partial,Rollback,Mapped}Mir.lean |
        xargs -P "$jobs" -n 1 bash -ec 'compile "$1"' _
    cp "$v"/Dyn{RestartSource,ShardMir,ImportsMir,LayoutMir,EmitMir,FlowMir,PltX86Mir,HeadersRust,ScratchMir}.lean .
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs "$jobs" \
        --flag=-DwarningAsError=true \
        Decision BooleanChanges Scalar ByteCases \
        DynImportsMir DynLayoutMir DynEmitMir DynFlowMir DynPltX86Mir \
        ElfExpr PltFields RelaFields DynHeadersRust HeaderOrder DynScratchMir
    local modules=(DemandCache)
    audit_modules DemandCache header_eq table_eq previous_eq
    modules=(DemandGates)
    audit_modules DemandGates resized_eq scan_eq first_eq
    modules=(HeaderFloor)
    audit_modules HeaderFloor short_eq floor_eq
    modules=(HeaderVisibility)
    audit_modules HeaderVisibility interpreter_eq
    modules=(DeferredSites)
    audit_modules DeferredSites record_eq report_eq
    run_wave header_layout scan_locations control_restart_gates lto_resolution control_shard_guards
    # These checks only read the compiled modules. Keep each Lean process
    # independent so a failed proof or mutation test fails the whole batch.
    printf '%s\n' Dispatch Transaction Publication Movement Selection DemandPaths Allocation Retention Planner \
        Tables Imports Writer Layout Hash Emit Plt Tls GotFlow FlowSlots Flow Placement PlacementScript \
        Records Headers Wire WireSwap MergeLookup MergePacking BackendRoutes AuthPaths \
        ScanPaths ScratchPaths ArchivePaths ArchiveQueue ArchivePublication Occurrences ShardWorker ShardSlots ShardInit ShardSpelling ShardBinding \
        GlobalRecords GlobalRecordRoutes GlobalEffectsChecks GlobalSourceChecks GlobalInvocationChecks \
        Provider OrderKey OrderSort PltRisc PltWords PltI386 RestartPaths |
        xargs -P "$jobs" -n 1 bash -ec '"$lean" -DwarningAsError=true --run "$1.lean"' _
}

# The routes of the ELF driver. Its sites are found by name, so these programs
# have no digests. They need a directory of their own because the dispatch
# check selects other functions of the same crate.
driver_routes() (
    mkdir "$out/driver"
    cd "$out/driver"
    export LEAN_PATH="$PWD:$out:$libs"
    local manifest="$src/control/driver.manifest" crate
    local -a packages=() args=()
    mapfile -t packages < <(awk 'NF && !/^#/ { print "bald-" $1 }' "$manifest" | LC_ALL=C sort -u)
    for crate in "${packages[@]}"; do args+=(-p "$crate"); done
    frontend --ullbc --dest "$PWD" -- --locked --no-default-features --lib "${args[@]}"
    printf '%s\n' "${packages[@]}" |
        xargs -P "$jobs" -n 1 bash -ec 'control_program "$@"' _ "$aeneas" "$manifest"
    cp "$v"/{LinkSchedule,LinkRoutes,LinkRoutesMir}.lean "$src"/control/Driver{Graph,Paths}.lean .
    local -a modules=(LinkSchedule LinkRoutes LinkRoutesMir DriverGraph DriverPaths)
    for crate in "${packages[@]}"; do modules+=("Control_${crate//-/_}"); done
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' "${modules[@]/%/.lean}"; then
        echo "Unexpected declaration in the driver proof" >&2
        exit 1
    fi
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs "$jobs" \
        --flag=-DwarningAsError=true "${modules[@]}" | tee driver.log
    grep -Fxq "'LinkRoutes.driver' depends on axioms: [propext, Classical.choice, Quot.sound]" driver.log
    grep -Fxq "'LinkRoutes.starts' depends on axioms: [propext, Classical.choice, Quot.sound]" driver.log
    "$lean" -DwarningAsError=true --run DriverPaths.lean
)

# The calls that section GC makes to its proved parts.
gc_calls() (
    mkdir "$out/gc-calls"
    cd "$out/gc-calls"
    export LEAN_PATH="$PWD:$out:$libs"
    local manifest="$src/control/gc.manifest" crate
    local -a packages=() args=() modules=(Observe)
    mapfile -t packages < <(awk 'NF && !/^#/ { print "bald-" $1 }' "$manifest" | LC_ALL=C sort -u)
    for crate in "${packages[@]}"; do args+=(-p "$crate"); done
    frontend --ullbc --dest "$PWD" -- --locked --no-default-features --lib "${args[@]}"
    printf '%s\n' "${packages[@]}" |
        xargs -P "$jobs" -n 1 bash -ec 'control_program "$@"' _ "$aeneas" "$manifest"
    cp "$src"/control/{Observe,GcCalls}.lean .
    for crate in "${packages[@]}"; do modules+=("Control_${crate//-/_}"); done
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs "$jobs" \
        --flag=-DwarningAsError=true "${modules[@]}"
    "$lean" -DwarningAsError=true --run GcCalls.lean
)

translate() {
    local file=$1 package=$2
    shift 2
    frontend "$@" --dest-file "$out/$file.llbc" \
        -- --locked -p "bald-$package" --lib --no-default-features
    extract "$file"
}

extract() {
    local file=$1
    shift
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -strict-joins "$@" -dest . "$file.llbc"
}

# Standalone Rust harness with a small boundary for external services.
standalone() {
    local file=$1
    shift
    "$charon" rustc --preset=aeneas --sysroot default --no-doc-comments \
        --dest-file "$out/$file.llbc" "$@" -- --crate-name "$file" --crate-type lib \
        --edition 2024 -A dead_code -A unused_imports "$file.rs"
    extract "$file"
}

# Each link must elaborate against a freshly generated function, with no
# skipped proofs or new assumptions. Check the transitive proof dependencies.
refines() {
    local gen=$1 name=$2 thm
    local namespace=${proof_namespace:-$name}
    shift 2
    cp "$v/${name}Mir.lean" "$src/${name}Refines.lean" .
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' \
        "$gen.lean" "${name}Mir.lean" "${name}Refines.lean"; then
        echo "Unexpected declaration in $name proof" >&2
        exit 1
    fi
    compile "$gen.lean"
    compile "${name}Mir.lean"
    compile "${name}Refines.lean" | tee "$name.log"
    for thm in "$@"; do
        grep -Fxq "'$namespace.Extracted.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" "$name.log"
    done
}

binding() {
    frontend --no-code-duplication --start-from crate::select --start-from crate::select_common \
        --start-from crate::select_common_with_sections \
        --include bald_resolve_types --include bald_input_types --include bald_elf_types \
        --include bald_arithmetic::Pow2Alignment --include 'bald_arithmetic::_::round_up_saturating' \
        --include 'bald_arithmetic::_::get' \
        --dest-file "$out/select.llbc" -- --locked -p bald-resolve-binding --lib --no-default-features
    extract select -checks
    # ShortBytes is an opaque identity. No read or conversion is modeled.
    # The theorem quantifies over that identity and requires its preservation.
    grep -Fxq 'axiom bald_global_name.ShortBytes : Type' Select.lean
    sed -i 's/^axiom bald_global_name.ShortBytes : Type$/structure bald_global_name.ShortBytes where\n  addr : Std.Usize\n  len : Std.U32/' Select.lean
    refines Select LinkBinding ordinary
}

movement() {
    translate performance_policy performance-policy \
        --start-from crate::fast_relink::FastRelinkPolicy::replace_sooner_objects \
        --start-from crate::fast_relink::FastRelinkPolicy::replace_sooner_bytes
    refines PerformancePolicy LinkAdoption bytes objects
    translate elf_replace_index elf-replace-index --start-from crate::matching
    refines ElfReplaceIndex LinkClosure exact_matching key_fields
    # Translate the actual is_none_or callback on the two production records.
    frontend --no-code-duplication --start-from crate::patch --include bald_elf_replace_elf::Symbol \
        --include bald_elf_replace_copies::entry::Pinned --dest-file "$out/resize.llbc" \
        -- --locked -p bald-elf-replace --lib --no-default-features
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error -strict-joins \
        -focus-function 'patch::{impl * for *::{closure#31}<*>}::call_once' -dest . resize.llbc
    translate global_size elf-replace-image --no-code-duplication --start-from crate::eligible \
        --include bald_elf_replace_elf --include bald_elf_types
    cp "$v/LinkDemandMir.lean" "$src/LinkDemandRefines.lean" .
    local modules=(GlobalSize Resize LinkDemandMir LinkDemandRefines)
    audit_modules LinkDemand.Extracted eligible changed pending
    translate symbol_rows elf-replace-symtab --no-code-duplication \
        --start-from crate::definition::Definition::rows \
        --include bald_elf_replace_elf --include bald_elf_types
    cp "$v/LinkDemandRowsMir.lean" "$src/LinkDemandRowsRefines.lean" .
    modules=(SymbolRows LinkDemandRowsMir LinkDemandRowsRefines)
    audit_modules LinkDemand.Rows.Extracted rows
}

comdat_comparator() {
    translate resolve_types resolve-types --start-from crate::same_name
    refines ResolveTypes LinkComdat comparator
}

selection() {
    comdat_comparator
    translate elf_replace_copies elf-replace-copies --start-from crate::entry::Pinned::publish
    refines ElfReplaceCopies LinkPrefilter publish
}

allocation() {
    translate elf_replace_spans elf-replace-spans --start-from crate::Room::place \
        --start-from crate::Room::new --start-from crate::cursor::Cursor::take --include bald_arithmetic
    # The cursor proof covers Err and the preserved state. The text of
    # the diagnostic after the checked subtraction in Cursor::full is opaque.
    cp "$src/OverflowMode.lean" .
    compile OverflowMode.lean
    refines ElfReplaceSpans LinkAllocation create place append
}

octets() {
    cp "$v/RelrCodec.lean" "$src/RelrOctets.lean" "$src/IteratorStream.lean" "$src/IteratorIndex.lean" .
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' IteratorStream.lean IteratorIndex.lean; then
        echo "Unexpected declaration in IteratorStream or IteratorIndex" >&2
        exit 1
    fi
    "$lean" -DwarningAsError=true -o RelrCodec.olean RelrCodec.lean
    compile RelrOctets.lean
    compile IteratorStream.lean
    compile IteratorIndex.lean
}

repair() {
    frontend --start-from crate::apply --no-code-duplication --opaque crate::relaxed \
        --include bald_arithmetic --include bald_elf_types --dest-file "$out/elf_replace_reloc.llbc" \
        -- --locked -p bald-elf-replace-reloc --lib --no-default-features
    mkdir ElfReplaceReloc
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -strict-joins -split-files -dest ElfReplaceReloc elf_replace_reloc.llbc
    cp "$src"/ElfReplaceReloc/{Types,Funs}External.lean ElfReplaceReloc/
    cp "$v"/{RelrStoreCore,LinkLayoutCore,LinkRepairMir}.lean "$src"/LinkRepair*.lean .
    local modules=(ElfReplaceReloc/{TypesExternal,Types,FunsExternal,Funs} RelrStoreCore \
        LinkLayoutCore LinkRepairMir LinkRepairStore LinkRepairMath LinkRepairRefines LinkRepairSize)
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' "${modules[@]/%/.lean}"; then
        echo "Unexpected declaration in static writer proof" >&2
        exit 1
    fi
    for m in "${modules[@]}"; do compile "$m.lean"; done | tee repair.log
    local thm
    for thm in writer size_writer writer_all; do
        grep -Fxq "'LinkRepair.Extracted.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" repair.log
    done
}

# The symbol reader, image predicate and resolver have distinct Rust
# crate roots. Generate them with separate Lean namespaces.
target_readers() {
    frontend --no-code-duplication --start-from crate::Symbol::read --start-from crate::string \
        --dest-file "$out/symbol_input.llbc" \
        -- --locked -p bald-elf-replace-elf --lib --no-default-features
    mkdir SymbolInput
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -impl-namespace -strict-joins -split-files -dest SymbolInput symbol_input.llbc
    cp "$src/SymbolInput/FunsExternal.lean" SymbolInput/
    cp "$src/RelrInput.lean" .
    local m
    for m in SymbolInput/{Types,FunsExternal,Funs} RelrInput; do compile "$m.lean"; done

    frontend --no-code-duplication --start-from crate::eligible \
        --include bald_elf_replace_elf --include bald_elf_types --dest-file "$out/eligible.llbc" \
        -- --locked -p bald-elf-replace-image --lib --no-default-features
    mkdir Eligible
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -impl-namespace -strict-joins -split-files -dest Eligible eligible.llbc
    for m in Eligible/{Types,Funs}; do compile "$m.lean"; done
}

# Reuse the rustc layout from the full control pass. The focused job
# only needs the ELF64 struct, with no control-flow functions.
target_relocations() {
    global_record_inputs
    if [[ ! -f Control_bald_elf_abi.olean ]]; then
        frontend --ullbc --start-from crate::Rela --dest-file "$out/rela_layout.ullbc" \
            -- --locked -p bald-elf-abi --lib --no-default-features
        "$aeneas" -backend lean -lean-control -control-layout Rela=bald_elf_abi::Rela \
            -dest . rela_layout.ullbc
        compile Control_bald_elf_abi.lean
    fi
    frontend --no-code-duplication --start-from crate::Rela::read --start-from crate::Rela::resolve \
        --include bald_binary_read --include bald_elf_abi --dest-file "$out/rela_input.llbc" \
        -- --locked -p bald-elf-replace-elf --lib --no-default-features
    mkdir RelaInput
    # The external POD model checks type equality for this instantiation.
    "$aeneas" -backend lean -checks -no-progress-bar -sequential -abort-on-error \
        -impl-namespace -strict-joins -split-files -dest RelaInput rela_input.llbc
    cp "$src/RelaInput/FunsExternal.lean" RelaInput/
    local m
    for m in RelaInput/{Types,FunsExternal,Funs}; do compile "$m.lean"; done
}

target_lookup() {
    frontend --start-from crate::Bindings::target \
        --include bald_elf_replace_elf --include bald_elf_replace_reloc --include bald_elf_replace_copies \
        --include bald_elf_types --include bald_elf_reserved_symbols \
        --include bald_elf_replace_plan::DATA_BOUNDS --dest-file "$out/resolve_target.llbc" \
        -- --locked -p bald-elf-replace-resolve --lib --no-default-features
    mkdir ResolveTarget
    # Let the translator emit both continuations of the short-circuit
    # escape test. Joining the borrowed callback here is unsupported.
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -impl-namespace -split-files -dest ResolveTarget resolve_target.llbc
    local m
    for m in ResolveTarget/{Types,Funs}; do compile "$m.lean"; done
}

# Eager global assignment supplies the fresh writer's address and flag
# tables. Keep both the GC bitmap and the zero-address discard test.
slot_assignment() {
    frontend --start-from crate::assign_globals --start-from crate::single_global \
        --include crate::FileSymbolContext --include bald_elf_types::STT_FILE \
        --include 'bald_elf_abi::_::is_undef' --include 'bald_elf_abi::_::is_abs' \
        --include bald_elf_abi::SHN_UNDEF --include bald_elf_abi::SHN_ABS \
        --include bald_elf_types::STT_SECTION --include bald_layout_placement::MERGE_SEC \
        --include 'bald_layout_placement::_::MERGE' \
        --include bald_input_types::SymbolValue --include 'bald_input_types::_::resolved_value' \
        --include 'bald_input_types::_::ZERO' --include bald_input_types::symbol_flags \
        --include bald_input_types::GlobalId --include 'bald_input_types::_::index' \
        --include bald_resolve_types::Global --include bald_resolve_types::GlobalValues \
        --include bald_resolve_types::Definition --include bald_resolve_types::Resolution \
        --include 'bald_resolve_types::_::value' --include 'bald_resolve_types::_::get' \
        --include bald_elf_types::STT_TLS --include bald_elf_types::STT_NOTYPE \
        --include bald_layout_assign_state::PreparedLayout \
        --opaque 'crate::global_slot::_::_::call_once' \
        --include bald_resolve_types::ScriptSymbol --include bald_resolve_types::DynamicSource \
        --include bald_input_types::ObjectFile --include bald_input_types::InputSymbolId \
        --include bald_input_types::FileId --include bald_input_types::SectionId --include bald_input_types::SymbolId \
        --include bald_layout_assign_symbols::prep::GlobalPrep --include bald_layout_types::SectionLayout \
        --include bald_layout_placement::Placement --include bald_layout_placement::DROPPED \
        --include bald_layout_types::DynInfo --include bald_layout_types::DynamicMetadata \
        --include bald_resolve_types::TLS_REFERENCE --include bald_resolve_types::TLS_COMMON \
        --include bald_elf_abi::Sym \
        --include 'bald_input_types::_::sym_real_section' --include 'bald_input_types::_::from_u32' \
        --include bald_elf_types::SHN_UNDEF --include bald_elf_types::SHN_LORESERVE \
        --include bald_elf_types::SHN_XINDEX --include 'bald_elf_abi::_::sym_type' \
        --include bald_layout_types::CopyRelocation --include bald_layout_types::GlobalSet \
        --include bald_layout_placement::PlacementTarget --include 'bald_layout_placement::_::DROPPED' \
        --include 'bald_layout_placement::_::eq' \
        --dest-file "$PWD/global_slot.llbc" \
        -- --locked -p bald-layout-assign-locals --lib --no-default-features
    mkdir GlobalSlot
    "$aeneas" -backend lean -all-computable -sequential -no-progress-bar \
        -abort-on-error -split-files -impl-namespace -checks -namespace Slots -no-name-hints \
        -max-heartbeats 12000000 -max-recdepth 16384 -dest GlobalSlot global_slot.llbc
    cp "$src"/GlobalSlot/{TypesExternal,FunsExternal}.lean GlobalSlot/
}

occurrence_data() {
    frontend --start-from crate::original_lengths_fit --include bald_input_facts::member::GsymMeta \
        --start-from 'crate::_::keyed' --start-from 'crate::_::original' --start-from 'crate::_::name' \
        --start-from 'crate::_::set_local' --start-from 'crate::_::local' --start-from 'crate::_::wrapped' \
        --dest-file "$PWD/occ_data.llbc" -- --locked -p bald-resolve-occ --lib --no-default-features
    mkdir -p OccData
    "$aeneas" -backend lean -all-computable -sequential -no-progress-bar \
        -abort-on-error -split-files -impl-namespace -checks -namespace OccData -no-name-hints \
        -max-heartbeats 12000000 -max-recdepth 16384 -dest OccData occ_data.llbc
    cp "$src"/OccData/{TypesExternal,FunsExternal}.lean OccData/
}

source_ids() {
    frontend --start-from crate::InputSymbolId::from_usize_unchecked --dest-file "$PWD/source_id.llbc" \
        -- --locked -p bald-input-types --lib --no-default-features
    extract source_id -impl-namespace -checks -namespace SourceId
}

# Read the lazy archive table, including its Bloom filter and the
# equality predicate passed to hashbrown. Keep the candidate order open.
archive_probe() {
    frontend --start-from '{impl bald_resolve_names::KeyProbe for crate::LazyTable}::key' \
        --include bald_resolve_names::KeyProbe \
        --start-from crate::LazyTable::entry --start-from crate::EntryRef::key \
        --include crate::LazyTable::probe --include crate::LazyTable::may_contain \
        --start-from crate::LazyEntry::fresh --include crate::LazyEntry::matches \
        --include crate::LazyTable::bloom_slot --include crate::LazyEntry --include crate::EntryRef::new \
        --include bald_resolve_types::same_name --include bald_resolve_lazy_buffers::NameOrdinal \
        --start-from bald_resolve_lazy_buffers::NameOrdinal::new \
        --start-from bald_resolve_lazy_buffers::NameOrdinal::with_flags \
        --include bald_resolve_lazy_buffers::_::new --include bald_resolve_lazy_buffers::_::with_flags \
        --include 'bald_resolve_lazy_buffers::_::key' \
        --dest-file "$PWD/archive_probe.llbc" -- --locked -p bald-resolve-lazy-table --lib --no-default-features
    mkdir -p ArchiveProbe
    "$aeneas" -backend lean -all-computable -sequential -no-progress-bar \
        -abort-on-error -split-files -impl-namespace -checks -namespace ArchiveProbe -no-name-hints \
        -max-heartbeats 12000000 -max-recdepth 16384 -dest ArchiveProbe archive_probe.llbc
    cp "$src"/ArchiveProbe/{TypesExternal,FunsExternal}.lean ArchiveProbe/
    frontend --start-from crate::matching --start-from crate::use_partition --start-from crate::valid_partition \
        --dest-file "$PWD/name_keys.llbc" -- --locked -p bald-resolve-name-keys --lib --no-default-features
    extract name_keys -impl-namespace -checks -no-name-hints -namespace NameKeys
    frontend --start-from crate::extraction::ExtractionPolicy::lazy_shards \
        --start-from crate::extraction::PRODUCTION --dest-file "$PWD/archive_policy.llbc" \
        -- --locked -p bald-performance-policy --lib --no-default-features
    extract archive_policy -impl-namespace -checks -no-name-hints -namespace ArchivePolicy
}

key_numbers() {
    frontend --start-from crate::occurrence_key --start-from crate::shard_offsets \
        --start-from bald_resolve_shard_state::LOCAL_MASK --include bald_resolve_shard_state::LOCAL_MASK \
        --include bald_resolve_shard_state::SHARD_SHIFT \
        --start-from bald_resolve_shard_state::InitializedGlobals::new \
        --start-from bald_resolve_shard_state::InitializedGlobals::missing \
        --start-from bald_resolve_shard_state::InitializedGlobals::mark \
        --start-from bald_resolve_shard_state::InitializedGlobals::count \
        --include bald_resolve_shard_state::InitializedGlobals \
        --include 'bald_resolve_shard_state::_::new' --include 'bald_resolve_shard_state::_::position' \
        --include 'bald_resolve_shard_state::_::missing' --include 'bald_resolve_shard_state::_::mark' \
        --include 'bald_resolve_shard_state::_::count' --include 'bald_resolve_shard_state::_::index' \
        --start-from bald_resolve_types::shard_of_hash --include bald_resolve_types::shard_of_hash \
        --include bald_resolve_types::NSHARDS --include bald_input_types::NAME_SHARDS \
        --start-from crate::fresh_entry --start-from bald_resolve_names::ShardEntry::matches \
        --start-from bald_resolve_names::ShardEntry::table_hash --include 'bald_resolve_names::_::table_hash' \
        --include 'bald_resolve_names::_::new' --include 'bald_resolve_names::_::matches' \
        --start-from crate::encode_key --start-from bald_resolve_walk::region::keyed_local --include bald_resolve_walk::region::keyed_local \
        --start-from bald_resolve_names::lookup_key \
        --start-from bald_resolve_names::ShardEntry::rebase --start-from bald_resolve_shard_state::ShardGlobalId::rebase \
        --start-from bald_resolve_shard_state::ShardGlobalId::from_u32 --start-from bald_input_types::GlobalId::get \
        --start-from bald_resolve_names::ShardEntry::global_index --include 'bald_resolve_names::_::global_index' \
        --include bald_resolve_names::lookup_key --include 'bald_resolve_names::_::rebase' \
        --include 'bald_resolve_shard_state::_::rebase' \
        --include bald_resolve_names::global_of_known_key --include bald_resolve_names::key_position \
        --include bald_resolve_names::rank --include bald_resolve_names::KEY_WORD --include bald_resolve_occ::KEYED \
        --include bald_resolve_names::ShardEntry --include bald_resolve_shard_state::ShardGlobalId \
        --include 'bald_resolve_shard_state::_::from_u32' --include 'bald_input_types::_::from_u32' \
        --include 'bald_input_types::_::get' --include bald_input_types::GlobalId \
        --dest-file "$PWD/key_numbers.llbc" -- --locked -p bald-resolve-shards --lib --no-default-features
    extract key_numbers -impl-namespace -checks -namespace KeyNumbers
    frontend --start-from crate::key_words --start-from crate::number_range --start-from crate::rebase_keys \
        --dest-file "$PWD/key_bitmap.llbc" -- --locked -p bald-resolve-names --lib --no-default-features
    extract key_bitmap -impl-namespace -checks -namespace KeyBitmap
    frontend --start-from crate::global_bases --dest-file "$PWD/key_prefix.llbc" \
        -- --locked -p bald-resolve-shards --lib --no-default-features
    extract key_prefix -impl-namespace -checks -namespace KeyPrefix
}

comdat_mask() {
    frontend --start-from crate::mark_members --include bald_input_types::SectionId \
        --include 'bald_input_types::_::index' --dest-file "$PWD/comdat_mask.llbc" \
        -- --locked -p bald-resolve-comdat --lib --no-default-features
    extract comdat_mask -impl-namespace -checks -namespace ComdatMask
}

common_selection() {
    frontend --start-from crate::pack_checked --start-from crate::assign_values --start-from crate::value \
        --include bald_input_types::GlobalId --include 'bald_input_types::_::index' \
        --include bald_input_types::SymbolValue --include 'bald_input_types::_::resolved' \
        --include bald_arithmetic::Pow2Alignment --include 'bald_arithmetic::_::checked_align_up' \
        --include 'bald_arithmetic::_::align_down' --include 'bald_arithmetic::_::new' \
        --include bald_arithmetic::checked_align_up_pow2 \
        --dest-file "$PWD/common_pack.llbc" -- --locked --lib --no-default-features -p bald-layout-common-storage
    extract common_pack -impl-namespace -checks -namespace CommonPack
}

contribution_placement() {
    # Serial inputs and parallel chunks share the same checked cursor step.
    frontend --start-from bald_arithmetic::offsets::place --include bald_arithmetic::offsets::place \
        --include bald_arithmetic::Pow2Alignment \
        --include 'bald_arithmetic::_::checked_align_up' --include 'bald_arithmetic::_::align_down' \
        --dest-file "$PWD/contribution.llbc" -- --locked --lib --no-default-features -p bald-layout-bin-serial
    extract contribution -impl-namespace -checks -namespace Contribution
    # Encode the packed output number with the production From trait.
    frontend --start-from '{impl core::convert::From for crate::PlacementTarget}::from' \
        --include bald_layout_merge_types::OutputSectionId --include 'bald_layout_merge_types::_::get' \
        --dest-file "$PWD/output_index.llbc" -- --locked --lib --no-default-features -p bald-layout-placement
    extract output_index -impl-namespace -checks -namespace OutputIndex
    # Legacy constructors and destructors move by pointer width.
    frontend --start-from 'crate::legacy::Array::offset' --include crate::legacy::Array \
        --dest-file "$PWD/legacy_offset.llbc" -- --locked --lib --no-default-features -p bald-layout-placement
    extract legacy_offset -impl-namespace -checks -namespace LegacyOffset
}

# The planner and serial assignment use the same local values. The
# absolute case enters section_sym_value before touching deletion maps.
local_assignment() {
    frontend --start-from crate::value --start-from crate::eager::visit --include crate::evaluate \
        --include 'bald_input_types::_::resolved' --include 'bald_elf_abi::_::sym_type' \
        --start-from crate::ordinary_address --include crate::LocalLayout \
        --start-from crate::eager::assign --start-from crate::eager::flags \
        --start-from crate::eager::single_flags --start-from crate::eager::single_values \
        --include crate::eager::SingleValues --include 'bald_input_types::_::ZERO' \
        --include bald_input_types::SymbolValue --include 'bald_input_types::_::resolved_value' \
        --include bald_input_types::symbol_flags --include bald_elf_types::STT_SECTION \
        --include bald_elf_types::STT_TLS \
        --include bald_input_types::ObjectFile --include bald_input_types::InputSymbolId \
        --include bald_input_types::FileId --include bald_input_types::SectionId --include bald_input_types::SymbolId \
        --include bald_input_types::InputSectionId --include 'bald_input_types::_::index' \
        --include 'bald_input_types::_::sym_real_section' --include 'bald_input_types::_::from_u32' \
        --include 'bald_input_types::_::from_usize_unchecked' \
        --include bald_elf_abi::Sym --include 'bald_elf_abi::_::is_abs' --include 'bald_elf_abi::_::is_undef' \
        --include bald_elf_types::SHN_UNDEF --include bald_elf_types::SHN_LORESERVE \
        --include bald_elf_types::SHN_XINDEX --include bald_elf_abi::SHN_UNDEF --include bald_elf_abi::SHN_ABS \
        --include bald_layout_placement::Placement --include bald_layout_placement::DROPPED \
        --include bald_layout_placement::EH_FRAME_SEC --include bald_layout_placement::PlacementTarget \
        --include 'bald_layout_placement::_::DROPPED' --include 'bald_layout_placement::_::MERGE' \
        --include 'bald_layout_placement::_::EH_FRAME' --include 'bald_layout_placement::_::eq' \
        --include 'bald_layout_placement::_::output_section' --include 'bald_layout_placement::_::output_index' \
        --include bald_layout_merge_types::OutputSection --include bald_layout_merge_types::OutputSectionId \
        --include 'bald_layout_merge_types::_::from_u32' \
        --include 'bald_input_types::_::new' \
        --include bald_layout_assign_symbols::section_sym_value --include bald_layout_assign_symbols::last_fragment \
        --include 'bald_layout_merge_types::_::index' --include bald_layout_merge_types::MergeMapId \
        --include bald_layout_placement::MERGE_SEC \
        --include bald_layout_merge_types::FragMap \
        --include bald_layout_merge_types::Fragment \
        --include bald_elf_abi::Shdr \
        --include bald_layout_placement::InputOffset --include bald_layout_placement::RelaxedOffset \
        --include bald_layout_placement::Deletions --include 'bald_layout_placement::_::from' \
        --include 'bald_layout_placement::_::get' --include 'bald_layout_placement::_::remap_symbol' \
        --include 'bald_layout_placement::_::moves_symbols' \
        --dest-file "$PWD/local_value.llbc" \
        -- --locked -p bald-layout-local-value --lib --no-default-features
    mkdir LocalValue
    "$aeneas" -backend lean -all-computable -sequential -no-progress-bar \
        -abort-on-error -split-files -impl-namespace -checks -namespace Locals -no-name-hints \
        -max-heartbeats 12000000 -max-recdepth 16384 -dest LocalValue local_value.llbc
    cp "$src"/LocalValue/{TypesExternal,FunsExternal}.lean LocalValue/
}

# One ordinary global result including the updated assignment, size
# and name. The proof excludes entry into the general fallback.
global_assignment() {
    frontend --start-from 'crate::_::resolve_fast' --opaque 'crate::_::resolve_general' \
        --start-from bald_resolve_types::Global::undefined \
        --include 'bald_resolve_types::_::undefined' --include bald_resolve_types::RANK_UNDEF \
        --include bald_resolve_types::UniqueState --include 'bald_resolve_types::_::NONE' \
        --include bald_resolve_types::LostCopy --include bald_elf_types::STT_NOTYPE \
        --include crate::GlobalResolveContext --include crate::FastGlobalOut --include crate::GlobalOut \
        --include bald_resolve_types::Global --include bald_resolve_types::Definition \
        --include 'bald_resolve_types::_::visibility' --include 'bald_resolve_types::_::defined_info' \
        --include bald_resolve_types::RANK_WEAK --include bald_resolve_types::RANK_STRONG \
        --include bald_input_types::ObjectFile --include bald_input_types::InputSymbolId \
        --include bald_input_types::FileId --include bald_input_types::SectionId --include bald_input_types::SymbolId \
        --include bald_input_types::InputSectionId --include 'bald_input_types::_::index' \
        --include 'bald_input_types::_::new' --include 'bald_layout_placement::_::MERGE' \
        --include 'bald_resolve_types::_::name' \
        --include bald_input_types::SymbolValue --include 'bald_input_types::_::resolved' \
        --include 'bald_input_types::_::from_usize_unchecked' \
        --include bald_layout_assign_state::PreparedLayout --include bald_layout_types::SectionLayout \
        --include bald_layout_assign_symbols::prep::GlobalPrep \
        --include bald_elf_abi::Sym --include 'bald_elf_abi::_::sym_type' \
        --include bald_elf_types::SHN_UNDEF --include bald_elf_types::SHN_LORESERVE \
        --include bald_elf_types::SHN_ABS --include bald_elf_types::SHN_XINDEX \
        --include bald_elf_types::STT_TLS --include bald_elf_types::STT_GNU_IFUNC \
        --include bald_elf_types::STB_WEAK --include bald_elf_types::STB_GLOBAL \
        --include bald_elf_types::STB_GNU_UNIQUE --include bald_elf_types::plain_binding \
        --include bald_layout_placement::Placement --include bald_layout_placement::PlacementTarget \
        --include 'bald_layout_placement::_::output_section' --include 'bald_layout_placement::_::output_index' \
        --include bald_layout_placement::symbol_section \
        --include bald_layout_merge_types::OutputSection --include bald_layout_merge_types::OutputSectionId \
        --include 'bald_layout_merge_types::_::from_u32' \
        --dest-file "$PWD/global_fast.llbc" \
        -- --locked -p bald-layout-assign-values --lib --no-default-features
    mkdir GlobalFast
    "$aeneas" -backend lean -all-computable -sequential -no-progress-bar \
        -abort-on-error -split-files -impl-namespace -checks -namespace Globals -no-name-hints \
        -max-heartbeats 12000000 -max-recdepth 16384 -dest GlobalFast global_fast.llbc
    cp "$src"/GlobalFast/{TypesExternal,FunsExternal}.lean GlobalFast/
}

compile_target_modules() {
    # Keep the staged proof sources and the checked module list in sync.
    # The translated crates and their adapters are already in place.
    local m modules=("$@") sources=()
    for m in "${modules[@]}"; do
        case "$m" in
            LinkComdat) sources+=("$v/$m.lean") ;;
            Link*|LoopRounds|MarkHot|MarkMask) sources+=("$src/$m.lean") ;;
        esac
    done
    cp "${sources[@]}" .
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' "${modules[@]/%/.lean}"; then
        echo "Unexpected declaration in the replacement resolver refinement" >&2
        exit 1
    fi
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs "$jobs" \
        --flag=-DwarningAsError=true "${modules[@]}"
}

target_extract() (
    cd "$out/fresh"
    slot_assignment
    contribution_placement
    common_selection
    comdat_mask
    key_numbers
    archive_probe
    source_ids
    occurrence_data
    local_assignment
    global_assignment

    # These imports use only the translations above and the common octet
    # modules. Check them while the x86-64 dispatcher is still translating.
    export LEAN_PATH="$PWD:$out:$libs"
    local modules=(GlobalSlot/{TypesExternal,Types,FunsExternal,Funs}
        LocalValue/{TypesExternal,Types,FunsExternal,Funs}
        GlobalFast/{TypesExternal,Types,FunsExternal,Funs}
        Contribution OutputIndex LegacyOffset SourceId CommonPack ComdatMask LinkComdatMask
        LinkLocalLookup LinkLocalAbsolute LinkLocalCases LinkGlobalMetadata LinkGlobalFast
        LinkSlotLookup LinkSlotMask LinkSlotRefines LinkSlotDeferred LinkSlotWrites LinkSlotIter LinkSlotLoop
        MarkHot MarkMask KeyNumbers LinkKeyRank LinkKeyLookup LinkKeyRebase LinkKeyChoice LinkKeyAccept
        KeyBitmap LinkKeyByte LinkKeyWord LinkKeyCount LinkKeyNumbering LinkKeyTable LinkKeyRange
        KeyPrefix LinkKeyPrefix LinkKeyBases
        LinkKeyExtra LinkKeyIntern LinkKeyOrder LinkKeyMapped
        LinkKeyDistinct LinkKeyShard LinkKeyPrepare LinkKeyJoin LinkKeyRegions LinkKeyIdentity LinkKeyInverse
        LinkKeyGather LinkKeyMark LinkKeyChunks LinkKeyWords LinkKeyWindow
        LinkKeyPlan LinkKeyHome LinkKeyCoverage LinkKeyRanges
        LinkKeyItems LinkKeyLive LinkKeyDirectory LinkKeyGathered LinkKeyRoute
        LinkKeyCensus LinkKeyLimit LinkKeyGuards
        ArchiveProbe/{TypesExternal,Types,FunsExternal,Funs}
        LinkArchiveOrdinal LinkArchiveBloom LinkArchiveProbe LinkArchiveKey
        OccData/{TypesExternal,Types,FunsExternal,Funs} LinkOccLength LinkOccCheck LinkOccIdentity LinkOccWord LinkOccStore
        LinkScatterRows LinkScatterOffsets LinkScatterCounts LinkScatterStore LinkScatterWalk LinkScatterRanges
        LinkScatterMask LinkScatterSkip
        LinkReadyBit LinkReadyWord LinkReadyState
        LinkReadyRegion LinkReadyWalk LinkReadyFinish
        LinkArchiveRanges LinkArchiveBuild LinkArchiveQuery LinkArchiveCapacity
        ArchivePolicy LinkArchiveShards
        LinkBatchStaged LinkArchiveBuckets LinkArchiveInsert LinkArchiveFill)
    compile_target_modules "${modules[@]}"
)

target_check() (
    cd "$out/fresh"
    export LEAN_PATH="$PWD:$out:$out/reference:$libs"
    local modules=(LinkNativeAlign LinkNativeCursor LinkNativeGroup LinkNativeOutput
        LinkNativeRun LinkNativeLoads LinkNativeMap LinkNativeSections
        LinkLocalRead LinkLocalPhysical LinkLocalTable LinkLocalCells LinkLocalFind LinkLocalVisit LinkLocalPrefix
        LinkSlotContext LinkSlotBase LinkSlotArrays LinkSlotPrefix LinkSlotVisitor
        LinkSlotRows LinkSlotSingle LinkSlotInput LinkKeyRows
        LinkTarget LinkTargetLookup LinkTargetWeak LinkTargetImports LinkTargetSource
        LoopRounds LinkTargetReserved LinkTargetBounds LinkTargetWrite LinkTargetRefines LinkTargetRead LinkTargetInput
        LinkTargetRow LinkTargetExtended LinkTargetPhysical LinkTargetLocal LinkTargetExports
        LinkTargetEligible LinkTargetImage LinkTargetIndexed LinkTargetSearch LinkTargetScan LinkTargetZero
        LinkTargetRela LinkTargetRecord LinkTargetPatch LinkTargetApplied LinkTargetProofs
        LinkComdatRows LinkComdatSelect
        LinkComdat LinkComdatOwners LinkComdatShards LinkComdatWriters
        LinkSelectionState LinkSelectionTable LinkSelectionCommon LinkSelectionArchive
        LinkSelectionUpdate LinkSelectionReplay LinkSelectionKinds LinkSelectionRaw LinkBindingStrict LinkSelectionStrict
        LinkBindingCommon LinkCommonFold LinkCommonTarget LinkCommonKinds LinkCommonRefines LinkCommonBatch LinkCommonProofs
        LinkStorageStep LinkStorageLoop LinkStorageValues LinkStorageBlock LinkStorageAddress
        LinkBatchRead LinkBatchRoutes LinkBatchLookup LinkBatchSymbols LinkBatchWeak LinkBatchNames
        LinkBatchNumbering LinkBatchNative LinkBatchPartition
        LinkBatchOwners LinkBatchShared LinkBatchFields
        LinkBatchSizes LinkBatchStep
        LinkLegacyOffset LinkLegacyDecode LinkBatchLoop LinkLegacyCopy
        LinkGlobalRow LinkGlobalRetained LinkGlobalAbsolute LinkGlobalGeneral LinkGlobalPlacement LinkGlobalSection
        LinkGlobalTable LinkGlobalAssign LinkBatchRefines LinkBatchShards
        LinkBatchInputs LinkBatchRouting LinkBatchPhysical LinkBatchLld LinkBatchHistory
        LinkBatchKindRows LinkBatchDeclarations LinkBatchNormalize LinkBatchKindWriters LinkBatchRetained LinkBatchGuard
        LinkBatchActive LinkBatchUsed LinkBatchMetadata LinkBatchCollected
        LinkBatchSpelling LinkBatchWidths LinkBatchGathered LinkBatchDisabled
        LinkBatchDirectory LinkBatchFileIds LinkBatchBuckets LinkBatchEncounter
        LinkBatchMasked LinkBatchSkips LinkBatchLimit LinkBatchGuarded
        LinkBatchLengths LinkBatchChecked LinkBatchAbsolute
        LinkBatchPack LinkBatchRecords LinkBatchPackedFile LinkBatchPackedRanges LinkBatchPacked
        LinkBatchCarry LinkBatchLocal LinkBatchPackedWorkers LinkBatchPackedWalk
        LinkBatchPublish LinkBatchPublication LinkBatchPublished
        LinkGlobalUndefined
        LinkReadyBorrow LinkReadySpelling LinkReadyOriginal
        LinkReadySource LinkReadyVisit LinkReadyVisits LinkReadyCover LinkReadyNames LinkReadyImage
        LinkReadyParts LinkReadyJoin LinkReadyGlobal LinkReadyOrder
        LinkReadyQuery LinkReadySeed LinkReadyTarget LinkReadyFields LinkReadyTable
        LinkDefiningFiles LinkDefiningId LinkDefiningHeader LinkDefiningRows LinkDefiningWinner
        LinkDefiningState LinkDefiningPolicies LinkDefiningReplay
        LinkDefiningSymbol LinkDefiningView LinkDefiningSize
        LinkDefiningGlobals LinkDefiningIds LinkDefiningUse LinkDefiningReader LinkDefiningImage
        LinkDefiningSite LinkDefiningLocal
        LinkDefiningGlobal LinkDefiningSupply LinkDefiningWriters LinkDefiningOutputs
        LinkSlotInspect LinkSlotStatic LinkLocalFlags
        LinkDefiningPlain LinkEagerFiles LinkEagerDefinition LinkEagerGlobals
        LinkEagerContext LinkEagerLive LinkEagerFile
        LinkEagerRows LinkEagerArrays LinkEagerInput
        LinkEagerWriters LinkEagerImage
        LinkEagerOrigin LinkEagerAssignment LinkEagerSelect
        LinkEagerCorrect LinkEagerPhysical
        LinkEagerValues LinkEagerInstall LinkEagerBound
        LinkWorkerOrder LinkWorkerSlots LinkWorkerVisits
        LinkWorkerWrite LinkWorkerFiles LinkWorkerPlan
        LinkWorkerChunks LinkWorkerSlices LinkWorkerCallback
        LinkWorkerCollect LinkWorkerEager LinkWorkerContext
        LinkWorkerPolicy LinkWorkerCaller
        LinkResolverChoice LinkResolverPlacement LinkResolverRead
        LinkResolverGlobal LinkResolverWinner LinkResolverCommon
        LinkResolverLive LinkResolverSetup LinkResolverWorker LinkResolverCaller
        LinkEagerPlacement LinkEagerDirectory
        LinkLocalDirectory LinkLocalShared LinkEagerShared
        LinkEagerDiscard LinkEagerPlaced
        LinkArchiveNames LinkArchiveImage NameKeys LinkArchivePolicy
        LinkArchiveCapture LinkArchiveStorage LinkArchiveRetrieve
        LinkArchiveCount LinkArchiveDispatch LinkArchiveSelected
        LinkArchiveExternal LinkArchiveInput LinkArchiveState
        LinkArchiveDemand LinkArchiveExtract LinkArchiveChosen
        LinkWorkerScheduled
        LinkArchivePublished LinkArchiveAssembled
        LinkArchiveSingle LinkArchiveDirect LinkArchiveDirectRows
        LinkArchiveCompact LinkArchiveProduction
        LinkBatchProofs)
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' \
        "$out"/{SymbolInput,RelaInput}/{Types,FunsExternal,Funs}.lean "$out"/ResolveTarget/{Types,Funs}.lean \
        "$out"/Eligible/{Types,Funs}.lean "$out/RelrInput.lean"; then
        echo "Unexpected declaration in the replacement resolver refinement" >&2
        exit 1
    fi
    compile_target_modules "${modules[@]}"
    echo "ELF symbol and RELA readers, image eligibility, replacement targets and whole section writes verified"
)

# Compile the full reference contract with the standalone standard library.
# The final proof imports it alongside both freshly translated Rust crates.
reference_model() (
    mkdir "$out/reference"
    cd "$v"
    PATH="$(dirname "$lean"):$PATH" LEAN_PATH="$out/reference" \
        python3 "$root/scripts/compile-lean.py" --deps LinkReferenceProofs LinkHistoryOperands LinkHistorySections LinkPatchEvidence LinkPatchGroupedReceipt LinkPatchGapValidation LinkPatchValidate LinkPatchRefreshProofs LinkRetainedHistory LinkGuardHistory LinkHistoryArchProofs
)

# Translate the complete validated field operation, including the
# range getters, slice bounds, byte copy and mutable borrow write-back.
patch_fields() (
    mkdir "$out/fields"
    cd "$out/fields"
    export LEAN_PATH="$PWD:$out/reference:$libs"
    frontend --start-from crate::apply_validated_write \
        --include 'bald_output_patch_validate::ValidatedWrite' \
        --include 'bald_output_patch_validate::ValidatedRange' \
        --include 'bald_output_patch_validate::_::output' --include 'bald_output_patch_validate::_::as_range' \
        --include 'bald_output_patch_validate::_::bytes' --include 'bald_output_patch_validate::_::len' \
        --dest-file "$PWD/validated_field.llbc" \
        -- --locked -p bald-output-patch-windows --lib --no-default-features
    extract validated_field -impl-namespace -checks -namespace ValidatedField
    cp "$src"/LinkField{Write,Bytes,Program}.lean .
    local modules=(ValidatedField LinkFieldWrite LinkFieldBytes LinkFieldProgram)
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' "${modules[@]/%/.lean}"; then
        echo "Unexpected declaration in the validated field proof" >&2
        exit 1
    fi
    local m thm
    for m in "${modules[@]}"; do compile "$m.lean"; done | tee fields.log
    for thm in store exact_write Steps.effect publication; do
        grep -Fxq "'LinkPatch.Field.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" fields.log
    done
    echo "Translated field writes agree with the ordered patch program"
)

# Translate section admission and patch construction together with the
# comparison dispatcher. Check both borrowed scans as control and data.
patch_comparisons() (
    mkdir "$out/comparisons"
    cd "$out/comparisons"
    export LEAN_PATH="$PWD:$out/fields:$out/reference:$libs"
    local cargo=(--locked -p bald-input-patch-compare --lib --no-default-features)
    frontend --start-from crate::inspect --start-from crate::restore \
        --start-from 'bald_input_patch_spans::union::_::view' \
        --start-from bald_input_patch_compare::compare_output \
        --include 'bald_input_patch_spans::union::_::view' --include 'bald_input_patch_compare::compare_output' \
        --include 'bald_input_patch_spans::union::RegularWindows' \
        --include 'bald_input_patch_spans::union::_::len' --include 'bald_input_patch_spans::union::FOUR_BYTE' \
        --dest-file "$PWD/patch_policy.llbc" -- --locked -p bald-input-cache-patch --lib --no-default-features
    mkdir PatchPolicy
    (cd PatchPolicy && extract ../patch_policy -split-files -impl-namespace -checks -namespace PatchPolicy \
        -lean-external-class PatchPolicy.Scans)
    cp "$src"/PatchPolicy/FunsExternal.lean PatchPolicy/
    frontend --start-from crate::equal_gap --dest-file "$PWD/gap_equal.llbc" -- "${cargo[@]}"
    extract gap_equal -impl-namespace -checks -namespace GapEqual
    frontend --ullbc --start-from crate::compare_output \
        --dest-file "$PWD/bald_input_patch_compare.ullbc" -- "${cargo[@]}"
    "$aeneas" -backend lean -lean-control -dest . \
        -control-function 'gaps=bald_input_patch_compare::changed_gaps' -control-data gaps \
        -control-function 'matches=bald_input_patch_compare::matches_output' -control-data matches \
        bald_input_patch_compare.ullbc
    cp "$src"/LinkDecision*.lean .
    local modules=(PatchPolicy/{Types,FunsExternal,Funs} GapEqual Control_bald_input_patch_compare
        LinkDecisionOperands LinkDecisionControl LinkDecisionChecks LinkDecisionEqual LinkDecisionSlice
        LinkDecisionLoop LinkDecisionVector LinkDecisionInputs LinkDecisionPolicy LinkDecisionSource
        LinkDecisionHistory LinkDecisionAdmission LinkDecisionAssembly LinkDecisionBatch
        LinkDecisionEncoding)
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' "${modules[@]/%/.lean}"; then
        echo "Unexpected declaration in the comparison proof" >&2
        exit 1
    fi
    local thm
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs "$jobs" \
        --flag=-DwarningAsError=true "${modules[@]}" | tee comparisons.log
    for thm in equal dispatch dispatchExact realize Trace.determined trace publication; do
        grep -Fxq "'LinkPatch.Scan.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" comparisons.log
    done
    for thm in examine oversize resize placement precise select stores compileAll produce fresh encodable forecast; do
        grep -Fxq "'LinkPatch.Admission.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" comparisons.log
    done
    echo "Extracted Rust comparison decisions agree with publication replay"
)

# The nested Rust loops share the same input, deletion and output
# coordinates as the RV64 replay. Recover all three GapCopy fields.
patch_cuts() (
    mkdir "$out/cuts"
    cd "$out/cuts"
    export LEAN_PATH="$PWD:$out/fields:$out/reference:$libs"
    frontend --ullbc --start-from crate::gap_copies --dest-file "$PWD/bald_input_patch_spans.ullbc" \
        -- --locked -p bald-input-patch-spans --lib --no-default-features
    "$aeneas" -backend lean -lean-control -dest . \
        -control-function 'copies=bald_input_patch_spans::gap_copies' -control-data copies \
        bald_input_patch_spans.ullbc
    cp "$src"/LinkCut*.lean .
    local modules=(Control_bald_input_patch_spans LinkCutOperands LinkCutControl LinkCutChecks LinkCutHistory)
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' "${modules[@]/%/.lean}"; then
        echo "Unexpected declaration in the relaxed patch proof" >&2
        exit 1
    fi
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs "$jobs" \
        --flag=-DwarningAsError=true "${modules[@]}" | tee cuts.log
    local thm
    for thm in coordinates publication; do
        grep -Fxq "'LinkPatch.Relax.Extracted.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" cuts.log
    done
    echo "Extracted GapCopy fields agree with relaxed publications and loaded bytes"
)

# Interpret the cached sparse columns in isolation from the ULLBC
# graph over the full file builder.
patch_storage() (
    mkdir "$out/storage"
    cd "$out/storage"
    export LEAN_PATH="$PWD:$out/comparisons:$out/fields:$out/reference:$libs"
    frontend --start-from crate::has_size_word --start-from 'crate::_::check' --start-from 'crate::_::hash_field_offsets' \
        --start-from 'crate::_::section_sizes_offset' --include bald_input_types::SectionId \
        --include bald_input_types::SymbolId --include bald_input_types::DynamicSymbolId \
        --include bald_input_types::SymbolTableId --include bald_input_window_proof::WindowProofs \
        --include 'bald_input_types::_::index' --dest-file "$PWD/patch_cache.llbc" \
        -- --locked --no-default-features --lib -p bald-input-cache-fingerprint
    mkdir PatchCache
    "$aeneas" -backend lean -no-progress-bar -sequential -abort-on-error -checks -strict-joins \
        -split-files -impl-namespace -namespace PatchCache -dest PatchCache patch_cache.llbc
    cp "$src"/LinkBuilder{Cache,Offsets,Previous}.lean .
    local modules=(PatchCache/{Types,Funs}
        LinkBuilderCache LinkBuilderOffsets LinkBuilderPrevious)
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' "${modules[@]/%/.lean}"; then
        echo "Unexpected declaration in the patch cache proof" >&2
        exit 1
    fi
    local m thm
    for m in "${modules[@]}"; do compile "$m.lean"; done | tee storage.log
    grep -Fxq "'LinkPatch.Builder.Cache.separated' depends on axioms: [propext, Quot.sound]" storage.log
    grep -Fxq "'LinkPatch.Builder.Cache.hashFor' depends on axioms: [propext]" storage.log
    for thm in reads fields missing incomplete loaded sizeFor stored accepted; do
        grep -Fxq "'LinkPatch.Builder.Cache.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" storage.log
    done
    echo "Checked Rust cache mode selection, sparse hash offsets and section records"
)

# The iterator retains a borrow across its loop. Use the fork's typed
# control projection here and check the operand and branch semantics
# against the static history proof built by reference_model.
patch_windows() (
    mkdir "$out/windows"
    cd "$out/windows"
    export LEAN_PATH="$PWD:$out/fields:$out/comparisons:$out/reference:$libs"
    frontend --start-from crate::split_piece --start-from crate::copy_total --start-from crate::enough_work \
        --dest-file "$PWD/patch_split.llbc" -- --locked -p bald-output-patch-windows --lib --no-default-features
    extract patch_split -impl-namespace -checks -namespace PatchSplit
    frontend --ullbc --dest-file "$PWD/bald_output_patch_windows.ullbc" \
        -- --locked -p bald-output-patch-windows --lib --no-default-features
    "$aeneas" -backend lean -lean-control -dest . \
        -control-function 'copy=bald_output_patch_windows::copy_window' -control-data copy \
        -control-function 'parallel=bald_output_patch_windows::parallel_windows' -control-data parallel \
        -control-function 'size=parallel_windows::{impl * for *::{closure}<*>}::call_mut' -control-data size \
        -control-function 'key=parallel_windows::{impl * for *::{closure#1}<*>}::call_mut' -control-data key \
        -control-function 'overlap=parallel_windows::{impl * for *::{closure#2}<*>}::call_mut' -control-data overlap \
        -control-function 'launch=parallel_windows::{impl * for *::{closure#3}<*>}::call' -control-data launch \
        -control-function 'write=bald_output_patch_windows::write_operation' -control-data write \
        -control-function 'refill={bald_output_patch_windows::Slack*}::refill' -control-data refill \
        bald_output_patch_windows.ullbc
    cp "$src"/LinkWindow*.lean .
    local modules=(PatchSplit LinkWindowBudget LinkWindowSplit
        Control_bald_output_patch_windows LinkWindowOperands LinkWindowControl
        LinkWindowRefines LinkWindowHistory LinkWindowSchedule LinkWindowChecks
        LinkWindowVolume LinkWindowLocal LinkWindowAssembly LinkWindowExecution
        LinkWindowDriverArgs LinkWindowDriverState LinkWindowDriverControl
        LinkWindowDriverApply LinkWindowDriverChecks LinkWindowDecision)
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' "${modules[@]/%/.lean}"; then
        echo "Unexpected declaration in the copy window refinement" >&2
        exit 1
    fi
    local thm
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs "$jobs" \
        --flag=-DwarningAsError=true "${modules[@]}" | tee windows.log
    for thm in decoded byte requests_eq publication interleaving replay parallel_publication; do
        grep -Fxq "'LinkPatch.Extracted.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" windows.log
    done
    for thm in total cutoff split counted copy assemble applied dispatch complete; do
        grep -Fxq "'LinkPatch.Workers.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" windows.log
    done
    for thm in exactInputs refuse overlap parallel; do
        grep -Fxq "'LinkPatch.Driver.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" windows.log
    done
    grep -Fxq "'LinkPatch.Launch.execute' depends on axioms: [propext, Classical.choice, Quot.sound]" windows.log
    echo "Extracted Rust window copies agree with publication replay"
)

# Extract the full dispatcher as ordinary functions, independently
# of the TLS control-flow checks for the same crate.
fresh_extract() (
    cd "$out/fresh"
    # Keep the ordinary static decisions inside the translation. The
    # closures for dynamic places are unreachable when unapplied is absent.
    frontend --start-from crate::apply --include core::mem --include bald_elf_abi::Rela \
        --include bald_elf_abi::Shdr --include bald_elf_types --include bald_input_types \
        --include bald_output_apply_routing::plt_address --include bald_output_apply_x86_64_errors::range_error \
        --include bald_output_apply_types::RelocationLayout --include bald_output_apply_types::Job \
        --include bald_output_apply_types::DynamicLayout --include bald_reloc_scan::GF_RELAXABLE \
        --include bald_resolve_types::Resolution --include bald_resolve_types::Definition \
        --include bald_resolve_types::Global --include 'bald_output_apply_types::_::applied_symbolic_word' \
        --include 'bald_output_apply_types::_::symbolic_rela_word' \
        --include 'bald_output_apply_types::_::symbolic_rela_word32' \
        --include 'bald_output_apply_types::_::symbolic_loaded_word32' \
        --opaque 'bald_output_apply_types::_::applied_symbolic_word::_::call_once' \
        --include bald_output_apply_types::_::size_in_place --include bald_elf_abi::Sym \
        --include bald_reloc_scan::GF_DYNAMIC --include bald_reloc_scan::GF_BASE_REL \
        --include bald_reloc_scan::GF_STATIC_SIZE \
        --include bald_reloc_scan::GF_INTERPOSABLE --include bald_resolve_types::_::visibility \
        --include bald_reloc::size_in_place --include bald_reloc::symbol_size \
        --include bald_resolve_types::_::is_defsym_alias \
        --include bald_layout_placement::Deletions --include bald_layout_placement::_::is_empty \
        --opaque 'bald_output_apply_types::_::size_in_place::_::call_once' \
        --opaque 'bald_reloc::symbol_size::_::_::_::call_once' --opaque 'bald_input_types::_::sym_real_section' \
        --opaque crate::got::apply --opaque crate::tls::apply \
        --dest-file "$PWD/apply_x86.llbc" \
        -- --locked -p bald-output-apply-x86-64 --lib --no-default-features
    mkdir ApplyX86
    "$aeneas" -backend lean -all-computable -sequential -no-progress-bar \
        -abort-on-error -split-files -impl-namespace -namespace Direct -no-name-hints \
        -max-heartbeats 14000000 -max-recdepth 16384 \
        -dest ApplyX86 apply_x86.llbc
    cp "$src"/ApplyX86/{TypesExternal,FunsExternal}.lean ApplyX86/

    frontend --no-code-duplication --start-from crate::write32_at_off --start-from crate::write64_at_off \
        --start-from crate::pc32_value --start-from crate::check_i32 --start-from crate::check_word32 \
        --include bald_arithmetic::signed_word32 --include core::mem --start-from crate::field_fits \
        --include bald_elf_types --dest-file "$PWD/fresh_store.llbc" \
        -- --locked -p bald-output-apply-util --lib --no-default-features
    extract fresh_store

    # Read symbols by the index decoded from r_info, in both orders
    # used by the production loop before dispatch.
    frontend --start-from crate::symbol_value \
        --include bald_input_types::SymbolValue --include 'bald_input_types::_::get' \
        --include bald_input_types::symbol_flags --include bald_input_types::SymbolId \
        --include 'bald_input_types::_::index' --include bald_input_types::ObjectFile \
        --include 'bald_input_types::_::ZERO' --dest-file "$PWD/site_value.llbc" \
        -- --locked -p bald-output-apply-merge --lib --no-default-features
    mkdir SiteValue
    "$aeneas" -backend lean -all-computable -sequential -no-progress-bar -abort-on-error \
        -split-files -impl-namespace -checks -strict-joins -dest SiteValue site_value.llbc
    cp "$src"/SiteValue/{TypesExternal,FunsExternal}.lean SiteValue/
    # The outer loop bypasses the x86-64 dispatcher at some PC32 and PLT32 sites.
    frontend --no-code-duplication --start-from crate::scalar --include bald_elf_types \
        --dest-file "$PWD/scalar.llbc" -- --locked -p bald-output-apply-x86-64-section --lib --no-default-features
    mkdir Scalar
    "$aeneas" -backend lean -all-computable -sequential -no-progress-bar -abort-on-error \
        -split-files -impl-namespace -checks -strict-joins -dest Scalar scalar.llbc
    cp "$src"/Scalar/FunsExternal.lean Scalar/
)

fresh_check() (
    cd "$out/fresh"
    export LEAN_PATH="$PWD:$out:$out/reference:$libs"
    cp "$src"/LinkFastScalar.lean .
    cp "$src"/LinkFresh*.lean "$src"/LinkDispatch*.lean .
    local modules=(FreshStore LinkFreshStore LinkFreshInstall LinkFreshOperation
        SiteValue/{TypesExternal,Types,FunsExternal,Funs} LinkDispatchValues LinkDispatchValueInput
        ApplyX86/{TypesExternal,Types,FunsExternal,Funs} LinkDispatchSize LinkDispatchLookup
        LinkDispatchExample LinkDispatchAux LinkDispatchRoute
        LinkDispatchResult LinkDispatchAbsolute LinkDispatchSigned LinkDispatchRelative
        LinkDispatchRefines LinkDispatchWrite Scalar/{Types,FunsExternal,Funs}
        LinkFastScalar LinkDispatchInput LinkDispatchProofs LinkFreshRefines
        LinkFreshHistory)
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' "${modules[@]/%/.lean}"; then
        echo "Unexpected declaration in the fresh writer refinement" >&2
        exit 1
    fi
    local thm
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs "$jobs" \
        --flag=-DwarningAsError=true "${modules[@]}" | tee fresh.log
    for thm in bounds relative check narrow wide writer same_buffer link_agrees audit_agrees; do
        grep -Fxq "'LinkReference.Fresh.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" fresh.log
    done
    for thm in Encoded.evaluated Publication.translated ordinary; do
        grep -Fxq "'LinkHistoryNative.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" fresh.log
    done
)

reference_check() (
    export LEAN_PATH="$out:$out/reference:$libs"
    cp "$src"/Link{BindingGnu,ReferenceRefines}.lean .
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' Link{BindingGnu,ReferenceRefines}.lean; then
        echo "Unexpected declaration in the reference refinement" >&2
        exit 1
    fi
    compile LinkBindingGnu.lean | tee gnu.log
    grep -Fxq "'LinkBinding.Extracted.gnu' depends on axioms: [propext, Classical.choice, Quot.sound]" gnu.log
    compile LinkReferenceRefines.lean | tee reference.log
    local thm
    for thm in fold_refines resolve_target relocate loaded_site link_agrees audit_agrees; do
        grep -Fxq "'LinkReference.Extracted.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" reference.log
    done
    fresh_check
    target_check
)

# Keep the commit projection separate from the generated headers control
# module, which selects different functions from the same Rust crate.
patch_mutation() (
    mkdir "$out/mutation"
    cd "$out/mutation"
    export LEAN_PATH="$PWD:$out/windows:$out/fields:$out/comparisons:$out/reference:$libs"
    local crate thm
    patch_programs "$root" patch-commit.manifest bald-output-patch bald-output-io bald-fast-relink
    cp "$src"/LinkMutation*.lean .
    local modules=(Control_bald_output_patch LinkMutationMachine LinkMutationValues
        LinkMutationCalls LinkMutationStart LinkMutationIteration LinkMutationGaps LinkMutationFinish
        LinkMutationChecks LinkMutationWrites LinkMutationQueue
        Control_bald_output_io Control_bald_fast_relink
        LinkMutationOpenValues LinkMutationOpen LinkMutationStageValues LinkMutationStage
        LinkMutationPublishValues LinkMutationPublish LinkMutationEntryChecks
        LinkMutationRoute LinkMutationForecast LinkMutationVerified
        LinkMutationBatch LinkMutationDelivery)
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' "${modules[@]/%/.lean}"; then
        echo "Unexpected declaration in the patch commit proof" >&2
        exit 1
    fi
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs "$jobs" \
        --flag=-DwarningAsError=true "${modules[@]}" | tee mutation.log || renumber_hint --patch
    for thm in Route.grants Route.committed; do
        grep -Fxq "'LinkPatch.Mutation.$thm' depends on axioms: [propext, Quot.sound]" mutation.log
    done
    for thm in Open.decoded Stage.decoded Publish.decoded Commit.decoded execute unique mapped \
        Route.deterministic Route.predict Route.verified \
        Batch.execute Batch.effect Batch.quiet Batch.determined; do
        grep -Fxq "'LinkPatch.Mutation.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" mutation.log
    done
    echo "Checked Rust patch entry, staging, writes, early publication and completion replay"
)

patch_validation() (
    mkdir "$out/validation"
    cd "$out/validation"
    export LEAN_PATH="$PWD:$out/mutation:$out/windows:$out/fields:$out/comparisons:$out/reference:$libs"
    local crate thm
    patch_programs "$root" patch-validation.manifest bald-output-patch-validate bald-input-cache-patch
    cp "$src"/LinkValidation*.lean "$src"/LinkBuilder{Section*,File*,Callback*,Iteration,Checks}.lean .
    local modules=(Control_bald_output_patch_validate Control_bald_input_cache_patch
        LinkBuilderFileValues LinkBuilderFile LinkBuilderCallbackValues LinkBuilderCallbacks
        LinkBuilderSectionValues LinkBuilderSectionCalls LinkBuilderIteration LinkBuilderChecks
        LinkValidationRangeValues LinkValidationRanges LinkValidationFiles
        LinkValidationWindowValues LinkValidationWindow
        LinkValidationGapValues LinkValidationGap LinkValidationGapChecks
        LinkValidationDriverValues LinkValidationDriver
        LinkValidationChecks LinkValidationAssembly LinkValidationPlan
        LinkValidationGapAssembly LinkValidationMixed LinkValidationPublication LinkValidationEnumeration)
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' "${modules[@]/%/.lean}"; then
        echo "Unexpected declaration in the patch validation proof" >&2
        exit 1
    fi
    # The two large graphs each have about a thousand blocks.
    # Their kernel reductions need several GB each, so run those one at a time.
    local heavy=(LinkBuilder{File,Callbacks,Iteration} LinkValidation{Window,Gap,Driver})
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs "$jobs" \
        "${heavy[@]/#/--heavy=}" --flag=-DwarningAsError=true "${modules[@]}" | tee validation.log || renumber_hint --patch
    for thm in Bounds.decoded Files.decoded Window.decoded Gap.decoded Driver.decoded selects assembled planned direct \
            Combined.coordinates Combined.selects Combined.assembled Combined.planned Combined.direct \
            Combined.enumerated; do
        grep -Fxq "'LinkPatch.Validation.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" validation.log
    done
    for thm in File.decoded Callbacks.decoded Iteration.decoded; do
        grep -Fxq "'LinkPatch.Builder.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" validation.log
    done
    echo "Checked Rust patch construction, window and gap validation and trace-independent execution"
)

patch_candidates() (
    mkdir "$out/candidates"
    cd "$out/candidates"
    export LEAN_PATH="$PWD:$out/storage:$out/validation:$out/mutation:$out/windows:$out/fields:$out/comparisons:$out/reference:$libs"
    cp "$src"/LinkBuilderUnion.lean "$src"/LinkCandidate*.lean .
    local modules=(LinkBuilderUnion LinkCandidateRow LinkCandidatePrepare LinkCandidateIssue
        LinkCandidateFiles LinkCandidateReplay LinkCandidateDirect
        LinkCandidateProjection LinkCandidateOrdinary LinkCandidateAligned
        LinkCandidateHashes LinkCandidateNotes LinkCandidateExecute LinkCandidatePublication LinkCandidateCombined LinkCandidateReceipt)
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' "${modules[@]/%/.lean}"; then
        echo "Unexpected declaration in the patch candidate proof" >&2
        exit 1
    fi
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs "$jobs" \
        --flag=-DwarningAsError=true "${modules[@]}" | tee candidates.log
    local thm
    for thm in viewed counted Row.skipped Row.admitted Row.chosen Row.selected Row.admittedAll \
        checked fields windows callbacks decoded certified stores direct \
        Row.skipping Row.ready_eq Row.placement Row.faithful Row.selection Aligned.prepare_eq fromCache \
        Row.field Row.bounded Row.updated Row.quietNotes Row.notes Aligned.save_eq produced published \
        combined publishAll confirmed; do
        grep -Fxq "'LinkPatch.Builder.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" candidates.log
    done
    for thm in enumerated complete Row.Bound.present; do
        grep -Fxq "'LinkPatch.Builder.$thm' depends on axioms: [propext, Quot.sound]" candidates.log
    done
    grep -Fxq "'LinkPatch.Builder.Row.table_eq' depends on axioms: [propext]" candidates.log
    echo "Checked file candidates, hash updates, ordered writes and the validated mutation route"
)

# Patch proofs need the standalone model, but no freshly translated writer.
reference_patches() {
    reference_model
    touch "$out/reference-ready"
    patch_fields
    patch_comparisons
    run_wave patch_windows patch_storage patch_cuts
    patch_mutation
    patch_validation
    patch_candidates
}

requirements() {
    frontend --start-from crate::imports::Requirements::encode \
        --dest-file "$out/elf_replace_dynsym.llbc" \
        -- --locked -p bald-elf-replace-dynsym --lib --no-default-features
    mkdir ElfReplaceDynsym
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -checks -strict-joins -split-files -dest ElfReplaceDynsym elf_replace_dynsym.llbc
    cp "$v"/Dyn{Writer,Encode}Mir.lean "$src"/{DynBytes,DynEncodeRefines}.lean .
    local modules=(ElfReplaceDynsym/{Types,Funs} DynWriterMir DynEncodeMir DynBytes DynEncodeRefines)
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' "${modules[@]/%/.lean}"; then
        echo "Unexpected declaration in version encoder proof" >&2
        exit 1
    fi
    for m in "${modules[@]}"; do compile "$m.lean"; done | tee requirements.log
    grep -Fxq "'Relr.Dynamic.Encode.Extracted.encodeExact' depends on axioms: [propext, Classical.choice, Quot.sound]" \
        requirements.log
}

hash_index() {
    translate elf_hash elf-hash --start-from crate::gnu_hash --start-from crate::gnu_hash_cstr \
        --start-from crate::GnuHashShape::new --start-from crate::GnuHashShape::table_size
    cp "$v/DynIndexMir.lean" "$src"/DynHash{Loops,Groups,Refines}.lean .
    local modules=(ElfHash DynIndexMir DynHashLoops DynHashGroups DynHashRefines)
    audit_modules Relr.Dynamic.Index.Extracted plain string dimensions tableSize
}

# Check complete translations and their proofs in dependency order.
# Each caller supplies its local modules array and its public theorems.
audit_modules() {
    local ns=$1 m thm
    shift
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' "${modules[@]/%/.lean}"; then
        echo "Unexpected declaration in $ns" >&2
        exit 1
    fi
    for m in "${modules[@]}"; do compile "$m.lean"; done | tee "$ns.log"
    for thm in "$@"; do
        grep -Fxq "'$ns.$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" "$ns.log"
    done
}

lto_resolution() {
    cp "$v/DynLtoMir.lean" .
    local modules=(DynLtoMir LtoDecision)
    audit_modules LtoDecision defined_eq lost_eq exclude_eq reference_eq script_eq overrideRef_eq \
        route_eq routeRef_eq routeDef_eq noRef_eq irRef_eq nativeDef_eq irDef_eq hidden_eq \
        exportable_eq prevail_eq exports_eq otherIR_eq noDef_eq
    "$lean" -DwarningAsError=true --run LtoChanges.lean
}

tls_layout() {
    translate layout_segments layout-segments \
        --start-from crate::tls_layout_in --start-from crate::has_tls_sections_in \
        --include bald_arithmetic --include bald_address_domains --include bald_elf_types \
        --include bald_elf_ppc64::TP_OFFSET --include bald_elf_m68k::TP_OFFSET \
        --include bald_layout_placement::TCB_SIZE_AARCH64 --include bald_output_section_bits \
        --include bald_layout_merge_types --include bald_layout_types::TlsInfo
    cp "$v/DynTlsLayoutMir.lean" "$src"/{Straight,DynTlsFilter,DynTlsLoop,DynTlsRefines}.lean .
    local modules=(LayoutSegments DynTlsLayoutMir Straight DynTlsFilter DynTlsLoop DynTlsRefines)
    audit_modules Relr.Dynamic.TlsLayout.Extracted segment reservation
}

# Needs both the compiled target model from wire and the filter from prepare.
header_layout() {
    translate header_phdr layout-segments --start-from crate::has_phdr_header --include bald_args_elf
    # Let rustc evaluate ELF32/ELF64. Records.lean independently checks the
    # initializers and their field offsets against rustc's record layouts.
    translate header_sizes layout-placement --consts values --include bald_elf_types \
        --include bald_elf_abi --start-from crate::ehdr_size --start-from crate::phdr_size \
        --start-from crate::shdr_size --start-from crate::sym_size
    translate layout_unloaded layout-unloaded --start-from crate::room
    cp "$src/DynHeaderRefines.lean" .
    local modules=(HeaderPhdr HeaderSizes LayoutUnloaded DynHeaderRefines)
    audit_modules Relr.Dynamic.Headers.Extracted programHeader sizes slack
}

scan_locations() {
    translate scan_locations undefined-references --start-from crate::Locations::push
    cp "$src/DynScanRefines.lean" .
    local modules=(ScanLocations DynScanRefines)
    audit_modules Relr.Dynamic.Scan.Extracted push prefixSites diagnostic
}

placement_alignment() {
    translate layout_script_output layout-script-output --start-from crate::congruent
    translate layout_user_placement layout-user-placement --start-from crate::next_segment_start \
        --start-from crate::pads_between --include bald_arithmetic --include bald_elf_types
    cp "$v"/{DynPlaceMir,DynPlace}.lean "$src"/{DynPlaceBits,DynPlaceMath,DynPlaceRefines}.lean .
    local modules=(LayoutScriptOutput LayoutUserPlacement DynPlaceMir DynPlace DynPlaceBits DynPlaceMath DynPlaceRefines)
    audit_modules Relr.Dynamic.Place.Extracted congruentValue segment alignChecked
}

placement() {
    placement_alignment
    frontend --start-from crate::eval --start-from crate::align_n --start-from crate::alignment \
        --no-code-duplication --dest-file "$out/script_operators.llbc" \
        -- --locked --lib --no-default-features -p bald-script-operators
    mkdir ScriptOperators
    cp "$src"/ScriptOperators/{TypesExternal,FunsExternal}.lean ScriptOperators/
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -strict-joins -split-files -dest ScriptOperators script_operators.llbc
    cp "$v/DynPlaceScriptMir.lean" "$src/DynOperators.lean" .
    local modules=(ScriptOperators/{TypesExternal,Types,FunsExternal,Funs} DynPlaceScriptMir DynOperators)
    audit_modules Relr.Dynamic.Place.Script.Extracted binary align legal
}

script_parser() {
    translate script_parse_policy script-parse-policy --start-from crate::binary_operator \
        --include bald_script_operators
    cp "$v/DynScriptTable.lean" "$src/DynScriptOps.lean" .
    local modules=(ScriptParsePolicy DynScriptTable DynScriptOps)
    audit_modules Relr.Dynamic.Script.Extracted binaryOperator token wrongRank
}

wire() {
    translate elf_types elf-types --no-code-duplication \
        --start-from crate::Arch::big_endian --start-from crate::Arch::is_32bit \
        --start-from crate::Arch::uses_rela --start-from crate::Arch::word_size \
        --start-from crate::Arch::got_entry_size --start-from crate::Arch::is_x86_family \
        --start-from crate::Arch::reloc_entry_size --start-from crate::Arch::e_machine
    translate elf_arch_dynamic elf-arch-dynamic --no-code-duplication \
        --start-from crate::dynamic --start-from crate::r_abs64 --start-from crate::r_copy \
        --start-from crate::r_dtpmod --start-from crate::r_dtpoff --start-from crate::r_glob_dat \
        --start-from crate::r_irelative --start-from crate::r_jump_slot --start-from crate::r_relative \
        --start-from crate::r_tlsdesc --start-from crate::r_tpoff64 --start-from crate::dtv_bias \
        --include bald_elf_amdgpu --include bald_elf_types --include bald_elf_loongarch --include bald_elf_m68k \
        --include bald_elf_ppc32 --include bald_elf_ppc64 --include bald_elf_ppc64_abi \
        --include bald_elf_sh4 --include bald_elf_sparc64 --include bald_elf_sparc64_plt
    translate wire_abi elf-abi --no-code-duplication \
        --start-from '{impl core::convert::TryFrom for crate::Rela32}::try_from'
    translate elf_byteorder elf-byteorder --no-code-duplication --start-from crate::record_size
    cp "$v"/{DynTargets,DynWireMir}.lean "$src"/{DynTargetsRefines,DynWireRefines,DynRecordSize}.lean .
    local modules=(DynTargets DynWireMir ElfTypes ElfArchDynamic DynTargetsRefines WireAbi DynWireRefines ElfByteorder DynRecordSize)
    audit_modules Relr.Dynamic.Wire.Extracted formats got_width x86_family codes device_codes x32_codes narrowRel narrowRela recordSize
}

merge_sections() {
    translate layout_bin_order layout-bin-order --no-code-duplication \
        --start-from crate::slot_advance --include bald_layout_bin_names \
        --include bald_incremental_slots --include bald_elf_types
    translate layout_bin_merge_core layout-bin-merge-core \
        --start-from crate::shard_of --start-from crate::dedup_result
    cp "$v/DynShardMir.lean" "$src/DynShardRefines.lean" .
    local modules=(DynShardMir LayoutBinMergeCore DynShardRefines)
    audit_modules Relr.Dynamic.Shard.Extracted shard word
    translate layout_default_names layout-default-names --no-code-duplication \
        --start-from crate::section_prefix
    translate elf_code_fill elf-code-fill --no-code-duplication --start-from crate::traps
    cp "$v/DynMergeRust.lean" "$src"/{DynSectionNames,DynSlotRefines,DynMergeRefines}.lean .
    modules=(DynMergeRust LayoutDefaultNames LayoutBinOrder ElfCodeFill
        DynSectionNames DynSlotRefines DynMergeRefines)
    audit_modules Relr.Dynamic.Merge.Extracted sectionPrefix reserve advance traps
}

backend() {
    # One extraction preserves type identity across dependencies and includes
    # the private record writers in the root package.
    translate backend output-dyn-relocs --no-code-duplication \
        --start-from crate::symbolic_type --start-from crate::unaligned_type \
        --start-from bald_elf_types::Arch::is_aarch64 --start-from bald_elf_types::Arch::got_reserved \
        --start-from bald_reloc::size_site --start-from bald_reloc::loader_type_site \
        --start-from bald_reloc::got_address_site --start-from bald_reloc::relr_word_site \
        --start-from bald_reloc::unaligned_dynamic_word --start-from bald_reloc::relr_packable \
        --start-from bald_elf_arch_dynamic::typed_relative_site --start-from bald_reloc_scan::tp_word \
        --start-from bald_reloc_scan::module_tls_word --start-from bald_reloc_scan::loader_type_word \
        --start-from bald_reloc_scan::nopie_weak_words --start-from bald_got_types::tls::own_module_dynamic \
        --include bald_elf_m68k --include bald_elf_ppc32 --include bald_elf_ppc64_abi \
        --include bald_elf_s390x --include bald_elf_sh4 --include bald_elf_sparc64_plt \
        --include bald_elf_types --include bald_elf_loongarch --include bald_elf_ppc64 \
        --include bald_elf_sparc64 --include bald_reloc_scan --include bald_got_types \
        --include bald_reloc --include bald_elf_arch_dynamic --include bald_elf_amdgpu
    translate classify elf-m68k --no-code-duplication --start-from crate::classify
    cp "$v"/{DynBackendMir,DynScanMir}.lean "$src/DynBackendRefines.lean" .
    local modules=(DynBackendMir DynScanMir Backend Classify DynBackendRefines)
    local ns=Relr.Dynamic.Backend.Extracted
    audit_modules "$ns" m68k reserved lowByte scalarEq pack prefixed size x32_sites absolute eqTarget tls got \
        tp typed neTarget wide loaderWord loaderSite own weak word absCode unaligned adjust symbolic
    grep -Fxq "'$ns.families' depends on axioms: [propext, Quot.sound]" "$ns.log"

    translate auth aarch64-pauth-got --no-code-duplication --start-from crate::packed \
        --start-from bald_pauth_data::Record::packable --start-from bald_aarch64_auth_relr::State::active \
        --start-from bald_aarch64_auth_relr::State::reserve --start-from bald_aarch64_auth_relr::State::next_hints \
        --include bald_aarch64_auth_relr --include bald_pauth_data --include bald_aarch64_pauth \
        --include bald_elf_abi --include bald_layout_merge_types --include bald_input_types --include bald_indexed_ids
    cp "$v/DynBackendAuthMir.lean" "$src"/{DynAuthHints,DynAuthRefines,RelrAuthRetry}.lean .
    modules=(Auth DynBackendAuthMir DynAuthHints DynAuthRefines RelrAuthRetry)
    ns=Relr.Dynamic.Backend.Auth.Extracted
    audit_modules "$ns" packable data got reserve next
    grep -Fxq "'Relr.Extracted.reservationRebound' depends on axioms: [propext, Classical.choice, Quot.sound]" "$ns.log"
    grep -Fxq "'$ns.active' depends on axioms: [propext, Quot.sound]" "$ns.log"
}

plt_arch() {
    translate riscv_encoding riscv-encoding --no-code-duplication \
        --start-from crate::patch_hi20 --start-from crate::patch_lo12_i
    translate elf_loongarch elf-loongarch --no-code-duplication --start-from crate::plt_entry
    translate elf_ppc32 elf-ppc32 --no-code-duplication --start-from crate::ha --start-from crate::lo
    translate elf_ppc64 elf-ppc64 --no-code-duplication --start-from crate::ha --start-from crate::lo
    translate output_plt_ppc64 output-plt-ppc64 --no-code-duplication --start-from crate::branch
    translate elf_sparc64 elf-sparc64 --no-code-duplication --include bald_elf_sparc64_plt \
        --start-from crate::small_plt_entry --start-from crate::large_plt_entry
    translate x86_retpoline x86-retpoline --no-code-duplication --start-from crate::i386_lazy_slot
    # Select the instruction closures and their transitive callees, including patch_adr.
    frontend --no-code-duplication --start-from crate::write_plt_aarch64 --start-from crate::arm_plt_split \
        --start-from crate::write_plt_s390x \
        --include bald_aarch64_encoding --include bald_input_types::GlobalId --dest-file "$out/plt_insn.llbc" \
        -- --locked -p bald-output-plt --lib --no-default-features
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error -strict-joins \
        -focus-function 'write_plt_aarch64::{impl * for *::{closure}*}::call' \
        -focus-function 'write_plt_aarch64::{impl * for *::{closure#1}*}::call' \
        -focus-function 'write_plt_aarch64::{impl * for *::{closure#2}*}::call' \
        -focus-function 'arm_plt_split::{impl * for *::{closure}*}::call' \
        -focus-function 'write_plt_s390x::{impl * for *::{closure}*}::call' -dest . plt_insn.llbc
    cp "$v/DynPltArchRust.lean" "$src"/DynPlt{Bits,Power,Riscv,Sparc,Loong,Arm,S390}.lean .
    local modules=(DynPltArchRust RiscvEncoding ElfLoongarch ElfPpc32 ElfPpc64 OutputPltPpc64
        ElfSparc64 X86Retpoline PltInsn DynPltBits DynPltPower DynPltRiscv DynPltSparc DynPltLoong DynPltArm DynPltS390)
    audit_modules Relr.Dynamic.PltArch.Extracted power32 power64 branch lazySlot high low riscv sparcSmall \
        sparcLarge hiPage loongJump loongLoad loong splitField armImmediate patchAdr adrp armAdd armLdr aarch64 s390
}

provider_order() {
    translate import_type dso-definitions --no-code-duplication \
        --start-from crate::DsoSym::import_type --include bald_elf_types
    cp "$v/DynSelectMir.lean" "$src/DynImportType.lean" .
    local modules=(DynSelectMir ImportType DynImportType)
    audit_modules Relr.Dynamic.Select.Extracted importType
    translate record_copy output-record-copy --no-code-duplication --start-from crate::coverage::expected_end
    # The nested word reader borrows the captured record. Allow Aeneas to
    # duplicate a continuation when it cannot join the two borrowing contexts.
    frontend --start-from crate::records --no-code-duplication --include bald_elf_abi \
        --include bald_elf_types --dest-file "$out/reloc_key.llbc" \
        -- --locked -p bald-output-reloc-order --lib --no-default-features
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -focus-function 'records::{impl * for *::{closure}<*>}::call' -dest . reloc_key.llbc
    cp "$v/DynOrderMir.lean" "$src"/Dyn{Prefix,OrderWords,RelocKey}.lean .
    modules=(DynOrderMir RecordCopy RelocKey DynPrefix DynOrderWords DynRelocKey)
    audit_modules Relr.Dynamic.Order.Extracted cursor load32 load64 isDefined classify narrow small wide staged
}

archive_state() {
    translate arch_state resolve-lazy-table --no-code-duplication \
        --start-from crate::Definition::is_defined --start-from crate::Definition::promotion \
        --start-from crate::Definition::decode --start-from crate::Definition::needs_provider
    cp "$v/DynArchiveQueueMir.lean" "$src/DynArchiveState.lean" .
    local modules=(DynArchiveQueueMir ArchState DynArchiveState)
    audit_modules Relr.Dynamic.Archive.Extracted encoding defined greatest
}

archive_selection() {
    archive_state
    translate growing resolve-group-growing --no-code-duplication \
        --start-from crate::note_definition --start-from crate::note_reference
    translate visits resolve-scan-order --no-code-duplication --start-from crate::ScanOrder::key \
        --start-from crate::ScanOrder::next_visit --start-from crate::ScanOrder::next_sweep
    cp "$v/DynArchiveMir.lean" "$src"/DynArchive{Flags,Order}.lean .
    local modules=(DynArchiveMir Growing Visits DynArchiveFlags DynArchiveOrder)
    audit_modules Relr.Dynamic.Archive.Extracted definition reference lld key visit sweep
}

planner() {
    cp "$v/RelrHistory.lean" .
    "$lean" -DwarningAsError=true -o RelrHistory.olean RelrHistory.lean
    translate planner_spans elf-replace-spans --start-from crate::Occupied::new \
        --start-from crate::Occupied::join_if_connected --start-from crate::Spans::contains
    proof_namespace=Relr.Planner refines PlannerSpans RelrPlanner make join lookup
}

retention() {
    bash "$root/scripts/cache-stamp-aeneas.sh" "$root" > cache_stamp.rs
    standalone cache_stamp --start-from crate::intact
    refines CacheStamp LinkCacheWire bytes check
}

# Re-extract the decision functions. Only data crossing the parser boundary
# and table or scan callbacks are parameters of the generated modules.
cli() {
    local name
    local -a base=(CliGroups CliInfo CliQuote CliMode CliPolicy CliArgs CliHistory CliDriver CliChoice CliOffers CliSource CliDeferred CliSlots CliResponse
        CliMultiple CliBracketState)
    local -a rust=(CliScan ElfMode CliWords CliFlavor CliHead CliInputs CliErrors CliUnresolved CliCommon CliQuoting CliInitial DriverOptionsTrie CliIndex
        CliPrefix/{Types,FunsExternal,Funs} CliGnu/{Types,FunsExternal,Funs}
        CliArity/{TypesExternal,Types,FunsExternal,Funs} CliParser/{TypesExternal,Types,FunsExternal,Funs}
        CliGuard/{TypesExternal,Types,FunsExternal,Funs} CliConflict
        CliCluster/{Types,FunsExternal,Funs}
        CliLimit/{Types,FunsExternal,Funs} CliAnswer/{TypesExternal,Types,FunsExternal,Funs}
        CliTail/{TypesExternal,Types,FunsExternal,Funs} CliWorkers/{TypesExternal,Types,FunsExternal,Funs})
    local -a proofs=(CliScanRefines CliModeRefines CliInputsRefines CliText CliSlotRefines CliDeferredRefines
        CliDiagnostics CliSlotGrammar CliSwitchRefines
        CliParserRefines CliPolicyRefines
        CliCursorRefines CliEmulationRefines CliByteBoundary CliNumericRefines CliCommonRefines
        CliPrefixRefines CliChoiceRefines CliReaderRefines CliGateRefines CliReservedRefines CliNamesRefines CliOfferRefines
        CliFilterRefines CliResolveRefines CliQuoteRefines
        CliWordsRefines CliSpelling CliJoined CliLongRefines CliCanonical
        CliSorted CliSortedFind CliSortedLookup CliSortedNames CliSortedTables CliSortedExact
        CliGnuCatalogue CliGnuKnown CliIdentities CliSingle
        CliPrefixNames CliPrefixChoice CliPrefixScan CliPrefixTable CliPrefixGuard CliPrefixInput CliPrefixRun
        CliShortOperand CliGnuRefines CliNormalize CliPrepare
        Straight CliTrieEdge CliTrieExact CliTrieChoice CliTrieLookup CliTriePolicy CliSchema CliNativeExact
        CliExtensions CliPePrefix CliPeWidths CliArityTables CliArityOrder CliArityPrefix CliArityRefines
        CliDarwin CliDarwinHeads CliDarwinMarker CliDarwinRefines
        CliWasmWords CliWasmSeek CliWasmPossible CliWasm CliWasmRefines CliWasmStartup
        CliStartupRefines CliInfoRefines
        CliMultipleRefines CliBracketRefines CliGroupCount CliArchiveRefines CliFinishRefines CliVisibleModes
        CliHeadRefines CliOperandRefines CliRouteRefines CliDispatchRefines
        CliJoinedRoute
        CliCount CliCountRefines CliThreadCounts CliThreadsRefines CliThreadParse CliThreadState
        CliThreadRequest CliThreadJoined CliThreadPrepare CliThreadRoute CliThreadRun CliThreadError
        CliThreadHistory CliValidateCoff CliValidateNames CliValidatePe CliValidateFlags CliValidateGnu
        CliValidateRefines CliValidateRun CliValidateThread CliFlavorRefines
        CliPathRefines CliRoleRefines CliRoleRun
        CliGuardNames CliGuardRefines CliGuardCoff CliGuardRun CliGuardPath
        CliClusterNames CliClusterWarning CliClusterScan CliClusterBounds
        CliClusterParse CliClusterRun CliClusterQueue
        CliGuardSpellings CliGuardSearch
        CliLimitSigned CliLimitCount CliLimitKey CliLimitParse CliLimitParts
        CliLimitSetting CliLimitGate CliLimitHistory CliLimitRoute
        CliSeparator CliSeparatorRun CliSeparatorRoute
        CliIndexCheck CliIndexArray CliIndexPath CliIndexNames CliIndexLongest
        CliElfTable CliMachoTable CliCoffTable CliMingwTable CliGnuTable
        CliShipped CliShippedRun
        CliControlHeads CliControlCursor CliControlCut CliControlRun CliControlShipped
        CliControlFold CliWarningNames CliWarningScan CliWarningRun
        CliAnswerScan CliAnswerHelp CliAnswerLimit CliAnswerPlan CliAudit)
    # The Rust adapter overrides fold. Extract its field projection and
    # callback along with the caller, and reuse the shipped validation proof.
    frontend --include bald_driver_option_bounds \
        --start-from crate::scan::warning_controls --opaque crate::validate \
        --include 'core::iter::adapters::filter_map::*::fold' \
        --include 'core::iter::adapters::filter_map::filter_map_fold' \
        --include 'core::iter::adapters::filter_map::FilterMap' \
        --start-from crate::scan::wasm_selected --start-from crate::scan::controls --include bald_args_spelling::program::Flavor \
        --include bald_args_spelling::wasm::separate_value \
        --opaque crate::scan::operand_count --include bald_args_spelling::program::macho_option \
        --start-from '{impl core::iter::traits::iterator::Iterator for crate::scan::Options}::next' \
        --start-from crate::scan::Options::new --start-from crate::ProgramDriver::grammar \
        --start-from crate::Driver::llvm --start-from crate::scan::selected_driver \
        --start-from crate::scan::Options::seek --start-from crate::scan::pe_emulation \
        --start-from crate::scan::select_pe --start-from crate::scan::pe_candidate \
        --start-from crate::scan::choose --opaque crate::scan::visible_override \
        --start-from crate::scan::Options::selection --include bald_args_spelling::scan::gnu_cpu_hint \
        --include bald_args_spelling::scan::joined_emulation \
        --include bald_args_spelling::scan::reserved_m_option --include bald_args_spelling::scan::before_equals \
        --include bald_args_spelling::m_single_or_prefix --include bald_args_spelling::m_long \
        --include bald_args_spelling::short_with_one_dash --dest-file "$out/cli_scan.llbc" \
        -- --locked -p bald-driver-options --lib --no-default-features
    extract cli_scan -filter-trait-methods
    # Extract the five promoted arrays separately so the generic lookup
    # proofs need not unfold thousands of constant rows.
    frontend --start-from crate::ELF --start-from crate::MACHO --start-from crate::COFF \
        --start-from crate::MINGW --start-from crate::GNU --dest-file "$out/cli_index.llbc" \
        -- --locked -p bald-driver-options --lib --no-default-features
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -strict-joins -namespace CliIndex -max-heartbeats 8000000 -max-recdepth 65536 -dest . cli_index.llbc
    translate cli_common args-spelling --no-code-duplication \
        --start-from crate::scan::CommonOperand::parse --start-from crate::scan::CommonOperand::count
    # Reuse the group state and both group queries from CliInputs.
    frontend --start-from crate::joined::separator --include bald_args_state \
        --include bald_args_common::InputKind --dest-file "$out/cli_tail.llbc" \
        -- --locked -p bald-args-parse-c --lib --no-default-features
    mkdir CliTail
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -strict-joins -namespace CliTail -split-files -dest CliTail cli_tail.llbc
    cp "$src"/CliTail/{TypesExternal,FunsExternal}.lean CliTail/
    sed -i '/^namespace CliTail$/a variable {σ : Type} [Platform σ]' CliTail/{Types,Funs}.lean
    # Reuse the already translated cursor and numeric lookahead with the worker handler.
    frontend --no-code-duplication \
        --start-from crate::Grammar::select --start-from crate::Threads::parse \
        --start-from crate::Threads::workers --start-from crate::Threads::thinlto_error \
        --include bald_args_spelling::numbers::llvm_unsigned \
        --include bald_args_spelling::auto_radix_digits \
        --start-from crate::Request::remaining --start-from crate::Threads::apply \
        --opaque bald_args_spelling::ArgumentCursor --opaque bald_args_spelling::scan::thread_count_operand \
        --dest-file "$out/cli_workers.llbc" -- --locked -p bald-args-threads --lib --no-default-features
    mkdir CliWorkers
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -strict-joins -split-files -dest CliWorkers cli_workers.llbc
    cp "$src"/CliWorkers/{TypesExternal,FunsExternal}.lean CliWorkers/
    # The signed error-limit reader uses the same unsigned parser as thread counts.
    frontend --no-code-duplication --start-from crate::setting --start-from crate::pending_for_reply \
        --include bald_args_state \
        --include bald_args_spelling::numbers::coff_error_limit --include bald_args_spelling::numbers::llvm_signed \
        --opaque bald_args_spelling::numbers::llvm_unsigned --dest-file "$out/cli_limit.llbc" \
        -- --locked -p bald-args-coff-error-limit --lib --no-default-features
    mkdir CliLimit
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -filter-trait-methods -strict-joins -namespace CliLimit -split-files -dest CliLimit cli_limit.llbc
    cp "$src/CliLimit/FunsExternal.lean" CliLimit/
    # Extract the early COFF decision with both of its control scans.
    frontend --no-code-duplication --start-from crate::information::plan \
        --start-from crate::information::coff_version_requested \
        --opaque bald_args_state::CoffLimit --include bald_args_state::PrintRequest \
        --include bald_driver_options::Driver --include bald_driver_options::scan::controls \
        --include bald_driver_options::scan::control_driver --opaque bald_args_coff_error_limit::pending_for_reply \
        --opaque bald_driver_options::scan::operand_count --opaque bald_args_pe_options::slash::is_help \
        --include 'bald_driver_options::*::eq' --dest-file "$out/cli_answer.llbc" \
        -- --locked -p bald-args-parser --lib --no-default-features
    mkdir CliAnswer
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -filter-trait-methods -strict-joins -namespace CliAnswer -split-files -dest CliAnswer cli_answer.llbc
    cp "$src"/CliAnswer/{TypesExternal,FunsExternal}.lean CliAnswer/
    # Abstract only the path payload and reuse the scanner's operand counter.
    # impl_def needs explicit binders for its own declaration.
    local opt=bald_driver_options.scan.Options.Insts.CoreIterTraitsIteratorIteratorPairSharedArgStrSharedASliceSharedArgStr
    grep -Fxq "  $opt" CliAnswer/Funs.lean
    sed -i '/^namespace CliAnswer$/a variable {π : Type} [Paths π]' CliAnswer/{Types,Funs}.lean
    sed -i '/^namespace CliAnswer$/a variable {σ : Type} [_root_.bald_driver_options.scan.Arity σ]' CliAnswer/Funs.lean
    sed -i "/^  $opt$/a\\  {σ : Type} [_root_.bald_driver_options.scan.Arity σ]" CliAnswer/Funs.lean
    translate driver_options_trie driver-options-trie --start-from crate::transition \
        --start-from crate::exact --start-from crate::lookup --start-from crate::sorted::find
    # Keep the compiled table, alias passes and emulation choices in the
    # same translation as the operand scanner's empty extra vocabulary.
    frontend --start-from crate::scan::gnu_expansion --start-from crate::scan::expanded_arity \
        --opaque crate::short_with_one_dash --opaque crate::parsed_long_option --opaque crate::scan::before_equals \
        --dest-file "$out/cli_prefix.llbc" -- --locked -p bald-args-spelling --lib --no-default-features
    mkdir CliPrefix
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -filter-trait-methods -strict-joins -split-files -namespace CliPrefix -dest CliPrefix cli_prefix.llbc
    cp "$src/CliPrefix/FunsExternal.lean" CliPrefix/
    # Both the parser and the arity scan reuse this exact-name lookup.
    frontend --no-code-duplication \
        --start-from crate::known_gnu_long_option --start-from crate::scan::gnu_operands \
        --opaque crate::scan::gnu_expansion --opaque crate::scan::before_equals \
        --opaque crate::short_with_one_dash --opaque crate::exact_gnu_long_option --opaque crate::gnu_required_option \
        --dest-file "$out/cli_gnu.llbc" \
        -- --locked -p bald-args-spelling --lib --no-default-features
    mkdir CliGnu
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -strict-joins -split-files -namespace CliGnu -dest CliGnu cli_gnu.llbc
    cp "$src/CliGnu/FunsExternal.lean" CliGnu/
    # Arity and validation share tables. Translate them without duplicating code,
    # separately from the loops that call it. Reuse the shared vocabulary
    # and emulation classifier. Include both sorted name tables. Only
    # the larger per-driver trie arrays are supplied as table inputs.
    frontend --no-code-duplication --start-from crate::scan::operand_count \
        --start-from crate::validate --start-from crate::Matched::pe_library --start-from crate::coff_question \
        --start-from crate::scan::pe_arity --opaque bald_args_spelling::scan::expanded_arity \
        --opaque crate::ELF --opaque crate::COFF --opaque crate::MACHO --opaque crate::MINGW --opaque crate::GNU \
        --opaque bald_args_spelling::scan::CommonOperand --dest-file "$out/cli_arity.llbc" \
        -- --locked -p bald-driver-options --lib --no-default-features
    mkdir CliArity
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -filter-trait-methods -strict-joins -namespace CliWidths -split-files -dest CliArity cli_arity.llbc
    cp "$src"/CliArity/{TypesExternal,FunsExternal}.lean CliArity/
    sed -i '/^namespace CliWidths$/a variable {σ : Type} [Tables σ]' CliArity/Funs.lean
    # Share the extracted validation and Matched record with the operand
    # scanner. The switch decision itself runs before the operand cursor.
    frontend --no-code-duplication --start-from crate::switch::inspect \
        --start-from crate::switch::Spellings::search --start-from crate::switch::Spellings::clusters \
        --start-from crate::single_dash_pe --opaque bald_args_spelling::gnu_prefix_collision \
        --opaque bald_args_spelling::scan::joined_emulation --opaque bald_args_spelling::scan::before_equals \
        --opaque bald_driver_options::scan::pe_arity \
        --opaque bald_driver_options::Matched --opaque bald_driver_options::validate \
        --dest-file "$out/cli_guard.llbc" -- --locked -p bald-args-pe-gnu --lib --no-default-features
    mkdir CliGuard
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -strict-joins -namespace CliGuard -split-files -dest CliGuard cli_guard.llbc
    cp "$src"/CliGuard/{TypesExternal,FunsExternal}.lean CliGuard/
    sed -i '/^namespace CliGuard$/a variable {σ : Type} [CliWidths.Tables σ]' CliGuard/Funs.lean
    frontend --no-code-duplication --start-from crate::misread_long_option \
        --include bald_args_spelling::scan::before_equals --dest-file "$out/cli_conflict.llbc" \
        -- --locked -p bald-args-gnu-clusters --lib --no-default-features
    extract cli_conflict -namespace CliConflict
    frontend --start-from crate::parse --start-from crate::enqueue --start-from crate::spell \
        --start-from crate::warn --opaque bald_args_spelling::known_gnu_long_option \
        --dest-file "$out/cli_cluster.llbc" -- --locked -p bald-args-gnu-clusters --lib --no-default-features
    mkdir CliCluster
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -filter-trait-methods -strict-joins -namespace CliCluster -split-files -dest CliCluster cli_cluster.llbc
    cp "$src/CliCluster/FunsExternal.lean" CliCluster/
    translate cli_quoting args-spelling --no-code-duplication \
        --start-from crate::scan::ResponseQuoting::parse --start-from crate::scan::ResponseQuoting::update
    translate cli_initial response --no-code-duplication --start-from crate::Quoting::initial
    translate elf_mode args-plain --no-code-duplication --include bald_args_elf \
        --include bald_args_output_mode --include bald_args_spelling::link_mode \
        --include bald_args_state::operand --start-from crate::link_mode::route \
        --start-from bald_args_output_mode::OutputMode::resolve \
        --start-from bald_args_output_mode::OutputMode::new --start-from bald_args_output_mode::OutputMode::saw_shared
    translate cli_words args-spelling --no-code-duplication \
        --start-from crate::ArgumentCursor::new --start-from crate::ArgumentCursor::next_if_map \
        --start-from crate::ArgumentCursor::split --start-from crate::ArgumentCursor::split_expanded \
        --start-from crate::canonical_parts --start-from crate::scan::parsed_long_alias
    translate cli_flavor response --no-code-duplication --include bald_env::isolated \
        --start-from crate::leading_flavor
    translate cli_head args-parser --no-code-duplication --start-from crate::next_option
    translate cli_inputs args-state --include bald_args_common \
        --start-from bald_args_common::finish_library_search \
        --opaque bald_args_common::InputKind --include bald_args_brackets \
        --start-from bald_args_common::MultipleDefinitions::set_long_option \
        --start-from bald_args_common::MultipleDefinitions::allow_from_z \
        --start-from bald_args_common::MultipleDefinitions::allowed \
        --start-from bald_args_brackets::InputGroups::new --start-from bald_args_brackets::InputGroups::advance \
        --start-from bald_args_brackets::InputGroups::gnu_unclosed --start-from bald_args_brackets::InputGroups::lld_error \
        --start-from bald_args_brackets::InputGroups::lib_error --start-from bald_args_brackets::InputGroups::set_coff_lazy \
        --start-from crate::InputState::push_state --start-from crate::InputState::pop_state \
        --start-from crate::InputState::input --start-from crate::ParseAction::information \
        --start-from crate::ShortVersion::select
    translate cli_errors args-parser --no-code-duplication \
        --include bald_args_pe_gnu --include bald_driver_options --include bald_args_last_wins \
        --include bald_args_pe_options::slash --start-from crate::word_role \
        --start-from crate::last_wins_grammar --start-from bald_args_last_wins::Occurrence::reject \
        --start-from bald_args_last_wins::Deferred::begin --start-from bald_args_last_wins::Deferred::coff \
        --start-from bald_args_last_wins::Deferred::map_info_error --start-from bald_args_last_wins::Deferred::without_map \
        --start-from bald_args_last_wins::Deferred::without_pdb --start-from bald_args_last_wins::Deferred::finish
    frontend --no-code-duplication --include bald_driver_options::Driver \
        --include bald_driver_options::ProgramDriver --opaque bald_driver_options::scan::selected_emulation \
        --include bald_driver_options::scan::pe_emulation --start-from crate::Emulation::overridden \
        --start-from crate::Emulation::named --start-from crate::Emulation::is_pe \
        --start-from crate::ParserDriver::grammar --start-from crate::ParserDriver::is_pe \
        --start-from crate::ParserDriver::lld_semantics --start-from crate::ParserDriver::elf_lld_syntax \
        --start-from crate::ParserDriver::script_search --start-from crate::ParserDriver::gnu_pe_i386 \
        --start-from crate::ParserDriver::prepare_argument --include bald_args_spelling::scan::gnu_short_takes_value \
        --dest-file "$out/cli_parser.llbc" -- --locked -p bald-args-pe-gnu --lib --no-default-features
    mkdir CliParser
    "$aeneas" -backend lean -all-computable -no-progress-bar -sequential -abort-on-error \
        -strict-joins -split-files -dest CliParser cli_parser.llbc
    cp "$src"/CliParser/{TypesExternal,FunsExternal}.lean CliParser/
    sed -i '/^namespace bald_args_pe_gnu$/a variable {σ : Type} [Resolve σ]' CliParser/Funs.lean
    # ResolvedPolicy is a newtype with a libraries method and a field of the same name.
    frontend --no-code-duplication --include bald_args_elf \
        --start-from crate::DiagnosticPolicy::action --start-from crate::DiagnosticPolicy::retain_output \
        --start-from crate::UnresolvedPolicy::set_mode --start-from crate::UnresolvedPolicy::set_defs \
        --start-from crate::UnresolvedPolicy::set_undefs --start-from crate::UnresolvedPolicy::set_allow_shlib_undefined \
        --start-from crate::UnresolvedPolicy::resolve --start-from crate::ResolvedPolicy::mode \
        --start-from crate::ResolvedPolicy::no_undefined --dest-file "$out/cli_unresolved.llbc" \
        -- --locked -p bald-args-unresolved --lib --no-default-features
    extract cli_unresolved -impl-namespace

    # The translator leaves external declarations for values crossing this boundary.
    # Make them arbitrary parameters. Leave every translated function body untouched.
    for name in 'std.path.PathBuf' 'bald_args_common.InputKind' 'bald_native_argv.Parse'; do
        grep -Fxq "axiom $name : Type" CliInputs.lean
    done
    sed -i '
        /^namespace bald_args_state$/a\
class Payloads (model : outParam Type) where\n  path : Type\n  kind : Type\n  argv : Type\nvariable {σ : Type} [Payloads σ]
        s/^axiom std\.path\.PathBuf : Type$/abbrev std.path.PathBuf := Payloads.path/
        s/^axiom bald_args_common\.InputKind : Type$/abbrev bald_args_common.InputKind := Payloads.kind/
        s/^axiom bald_native_argv\.Parse : Type$/abbrev bald_native_argv.Parse := Payloads.argv/
' CliInputs.lean
    grep -Fxq 'axiom anyhow.Error : Type' CliErrors.lean
    sed -i '
        /^namespace bald_args_parser$/a\
class Payload (model : outParam Type) where\n  error : Type\nvariable {σ : Type} [Payload σ]
        s/^axiom anyhow\.Error : Type$/abbrev anyhow.Error := Payload.error/
' CliErrors.lean
    grep -Fxq 'axiom scan.operand_count : Driver → Str → Option Str → Result Std.Usize' CliScan.lean
    sed -i '
        /^axiom scan\.operand_count /c\
class scan.Arity (model : outParam Type) where\n  count : Driver → Str → Option Str → Result Std.Usize\nvariable {σ : Type} [scan.Arity σ]\ndef scan.operand_count : Driver → Str → Option Str → Result Std.Usize := scan.Arity.count
' CliScan.lean
    # The iterator dictionary now calls next through the arity parameter.
    # Bind it explicitly because impl_def creates its own declaration.
    local iter=scan.Options.Insts.CoreIterTraitsIteratorIteratorPairSharedArgStrSharedASliceSharedArgStr
    grep -Fxq "impl_def $iter :" CliScan.lean
    sed -i "/^impl_def $iter :$/s/ :$/ {M : Type} [scan.Arity M] :/" CliScan.lean
    grep -Fxq 'axiom scan.visible_override : ProgramDriver → Slice Str → Bool → Result (Option Str)' CliScan.lean
    sed -i '
        /^axiom scan\.visible_override /c\
class scan.Emulation (model : outParam Type) where\n  resolve : ProgramDriver → Slice Str → Bool → Result (Option Str)\nvariable {σ : Type} [scan.Emulation σ]\ndef scan.visible_override : ProgramDriver → Slice Str → Bool → Result (Option Str) := scan.Emulation.resolve
' CliScan.lean
    grep -Fxq 'axiom validate : Driver → Str → Result (Option Matched)' CliScan.lean
    sed -i '
        /^axiom validate /c\
class Validation (model : outParam Type) where\n  check : Driver → Str → Result (Option Matched)\nvariable {υ : Type} [Validation υ]\ndef validate : Driver → Str → Result (Option Matched) := Validation.check
' CliScan.lean
    # The full check already compiled IteratorStream in octets.
    if [[ ! -f IteratorStream.olean ]]; then
        cp "$src/IteratorStream.lean" .
        compile IteratorStream.lean
    fi
    for name in "${base[@]}"; do cp "$v/$name.lean" .; done
    for name in "${proofs[@]}"; do
        if [[ $name =~ ^Cli(Elf|Macho|Coff|Mingw|Gnu)Table$ ]]; then
            python3 "$v/cli_indexes.py" "$root/crates/bald-driver-options/src" "${BASH_REMATCH[1],,}" >"$name.lean"
        elif [[ $name == CliSortedNames ]]; then
            python3 "$v/cli_catalogue.py" --packed "$root/crates/bald-driver-options/src" >"$name.lean"
        elif [[ $name == CliGnuCatalogue ]]; then
            python3 "$v/cli_catalogue.py" --gnu "$root/crates/bald-args-spelling/src/gnu-options.txt" >"$name.lean"
        elif [[ $name == CliIdentities ]]; then
            python3 "$v/cli_catalogue.py" --identities "$root/crates/bald-args-spelling/src/gnu-options.txt" >"$name.lean"
        elif [[ $name == CliSingle ]]; then
            python3 "$v/cli_catalogue.py" --single "$root/crates/bald-args-spelling/src/parsed-options.txt" >"$name.lean"
        elif [[ $name == CliLongRefines ]]; then
            python3 "$v/cli_catalogue.py" "$root/crates/bald-args-spelling/src/parsed-options.txt" >"$name.lean"
        else
            cp "$src/$name.lean" .
        fi
    done
    local -a modules=("${base[@]}" "${rust[@]}" "${proofs[@]}")
    if grep -nE '(^|[[:space:]])(axiom|opaque|sorry|admit|native_decide)\b' IteratorStream.lean "${modules[@]/%/.lean}"; then
        echo "Unexpected assumption in CLI proofs or translated Rust" >&2
        return 1
    fi
    # The largest array has nearly ten thousand rows. Use a larger Lean
    # thread stack and compile independent parts of the proof in parallel.
    python3 "$root/scripts/aeneas-lean-parallel.py" --lean "$lean" --jobs "${LEAN_NUM_THREADS:-3}" \
        --flag=-DwarningAsError=true --flag=--tstack=131072 "${modules[@]}"
    echo "CLI decision proofs and dependency audit passed"
}

jobs=${LEAN_NUM_THREADS:-3}
run_wave() {
    local -a names=()
    local fn running=0 status=0 slots=${wave_slots:-$jobs}
    for fn in "$@"; do
        while (( running >= slots )); do
            wait -n || status=$?
            running=$((running - 1))
        done
        "$fn" >"$out/wave-$fn.log" 2>&1 &
        running=$((running + 1))
        names+=("$fn")
    done
    while (( running > 0 )); do
        wait -n || status=$?
        running=$((running - 1))
    done
    for fn in "${names[@]}"; do
        cat "$out/wave-$fn.log"
    done
    return "$status"
}

spans_proofs() {
    planner
    allocation
}

wire_and_backend() {
    wire
    backend
}

reference_suite() {
    # Start the long dispatcher, symbol and global record work first. They write
    # disjoint files under fresh/ and share Cargo's locked target directory.
    # Join both groups before checking the proofs that combine their results.
    # The patch proofs take as long as all of that and share only the model.
    # Run these in the background: `||` would turn errexit off inside them.
    mkdir "$out/fresh"
    local patches status=0 patch_status=0
    reference_patches >"$out/patches.log" 2>&1 &
    patches=$!
    wave_slots=$((jobs > 1 ? jobs - 1 : 1)) run_wave fresh_extract target_extract target_relocations repair "$@" \
        binding target_readers target_lookup &
    wait "$!" || status=$?
    while (( status == 0 )) && [[ ! -e "$out/reference-ready" ]]; do
        kill -0 "$patches" 2>/dev/null || status=1
        sleep 1
    done
    if (( status == 0 )); then
        reference_check &
        wait "$!" || status=$?
    fi
    wait "$patches" || patch_status=$?
    cat "$out/patches.log"
    return $((status ? status : patch_status))
}

if [[ ${2-} == --cli ]]; then
    cli
    exit 0
fi

if [[ ${2-} == --reference ]]; then
    octets
    reference_suite placement_alignment archive_state comdat_comparator
    exit 0
fi

# The CLI proofs need IteratorStream, but none of the control graphs.
# Keep their result visible even if another crate changes its ULLBC.
# The independent Cargo invocations share the workspace MIR cache.
(
    octets
    if [[ ${2-} != --control ]]; then
        cli
    fi
) >"$out/wave-setup.log" 2>&1 &
setup_pid=$!
# Calling control_extract on the left of || disables errexit throughout
# the function, masking failed selectors and even digest mismatches.
control_extract &
extract_pid=$!
extract_status=0
wait "$extract_pid" || extract_status=$?
setup_status=0
wait "$setup_pid" || setup_status=$?
cat "$out/wave-setup.log"
if (( extract_status != 0 )); then
    exit "$extract_status"
fi
if (( setup_status != 0 )); then
    exit "$setup_status"
fi
# The reference suite supplies its own placement, archive and COMDAT prerequisites.
proofs=(wire_and_backend plt_arch requirements placement merge_sections
    archive_selection hash_index spans_proofs tls_layout provider_order
    retention selection movement script_parser driver_routes gc_calls)
if [[ ${2-} == --control ]]; then
    run_wave "${proofs[@]}"
else
    reference_suite "${proofs[@]}"
fi
control_check
