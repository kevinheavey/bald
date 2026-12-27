#!/usr/bin/env bash
# Focused MIR check. Use a fresh absolute output directory per profile.
#   verification/DriverNoDynamicInfo.sh extract FORK OUT true
#   verification/DriverNoDynamicInfo.sh controls FORK OUT true
#   LEAN_PATH=... verification/DriverNoDynamicInfo.sh prove FORK OUT true
# Repeat with false for unchecked overflow and debug assertions off.
# For prove, supply the matching pinned ELF catalog and compiled imports
# DriverScanSeedsControls, DriverAddressPassSettings, DriverAddressPassCommand,
# DriverGnuDomainExamples and DriverRawNoDyn. The generated control modules take precedence.
set -eo pipefail
root=$(git rev-parse --show-toplevel)
fork=$(realpath "${2:?expected stage, fork, output directory, true or false}")
out=$(realpath -m "${3:?missing output directory}")
case ${4:-} in
    true|false) checks=$4 ;;
    *) exit 2 ;;
esac
source "$root/scripts/aeneas-control.sh"
aeneas=$fork/bin/aeneas
charon=$fork/charon/bin/charon
mkdir -p "$out"
cd "$out"
manifest=$out/no-dynamic.txt
cat >"$manifest" <<'CONTROL'
layout-dyn ?shape build_dynamic_shape
layout-dyn ?intoInfo into_metadata
layout-build-options ?dynamicOptions dynamic_options
layout-build-options ?loader pie_loader
layout-assign-finish ?finish finish
aarch64-pauth-got ?requiresGot bald_aarch64_pauth_got::requires_dynamic
layout-dyn-inputs ?collect inputs::collect
output ?sections write_parallel::*::call @let dynamic = layout.dynamic.info.is_some()
layout-assign-sections ?prepare prepare
got-types ?authenticated authenticated
elf-common-policy ?dynamicList dynamic_list
layout-ifunc-aliases ?mergeFiles got::merge_files
layout-ifunc-aliases ?batch got::merge_all_global_addresses
got-types ?newGot new @GotTable { word: arch.got_entry_size()
reloc-scan-loop ?finishDemands finish @has_auth_data: self.has_auth_data
reloc-scan-loop ?finishMerge finish_for_got_merge
reloc-scan ?deduped deduped
got-types ?bounded bounded_global_prefix
elf-link-options ?linkOptions build @export_dynamic: args.elf.linking.export_dynamic
args-elf ?isPie is_pie
args-elf ?isShared is_shared
layout ?computeLayout compute @let branch_to_branch = inputs.options.target.branch_to_branch
layout ?replan compute_impl::*::call_mut @options.dynamic.scan.ppc64_tocs = tocs
ppc64-toc-plan ?mayNeed may_need
elf-types ?ppc is_ppc64
layout ?implement compute_impl
CONTROL
mapfile -t crates < <(awk '!seen[$1]++ {print "bald-" $1}' "$manifest")
case $1 in
    extract)
        control_environment
        export CARGO_TARGET_DIR="$out/target" CARGO_PROFILE_DEV_OVERFLOW_CHECKS=$checks
        export CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=$checks
        extract_group() {
            local crate
            local -a args=()
            for crate; do args+=(-p "bald-$crate"); done
            frontend --ullbc --dest "$out" -- --locked --no-default-features --lib "${args[@]}"
        }
        extract_group layout-dyn layout-build-options layout-assign-finish aarch64-pauth-got layout-dyn-inputs output
        extract_group layout-assign-sections got-types elf-common-policy
        extract_group layout-ifunc-aliases
        extract_group reloc-scan-loop reloc-scan
        extract_group elf-link-options args-elf
        extract_group layout ppc64-toc-plan elf-types
        ;;
    controls|prove)
        libs=$(cd "$fork/backends/lean" && unset LEAN_PATH && lake env printenv LEAN_PATH)
        export LEAN_PATH="$out:$libs${LEAN_PATH:+:$LEAN_PATH}"
        "$root/scripts/check-lean-version.sh" "$fork/backends/lean/lean-toolchain"
        if [[ $1 == controls ]]; then
            for crate in "${crates[@]}"; do
                control_program "$aeneas" "$manifest" "$crate"
                name=Control_${crate//-/_}
                lean -DwarningAsError=true -o "$name.olean" "$name.lean"
            done
        else
            cd "$root/verification/aeneas"
            for suffix in Shape Options Projection Borrows Auth Merge Finish Route Export Scan Production Controls Example Link Machine ''; do
                name=DriverNoDynamicInfo$suffix
                lean -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
            done
        fi
        ;;
    *) exit 2 ;;
esac
