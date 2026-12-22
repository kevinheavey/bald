# Sourced by the check-*-aeneas.sh scripts, which replay a mutation catalog
# in both overflow modes at once. Two lanes per mode fill a four-core runner:
# each fault runs charon, aeneas and lean one after another.
fault_lanes=${AENEAS_FAULT_LANES:-2}

# Print the catalog rows of one lane, without the header.
lane_rows() {
    awk -v lane="$2" -v lanes="$fault_lanes" 'NR > 1 && (NR - 2) % lanes == lane' "$1"
}

# Run "$1 LANE" for every lane. Join them all before returning, because the
# caller removes the shared inputs afterwards, and fail if any lane failed.
# Call it as a plain statement: in a condition, bash ignores errexit in lanes.
run_fault_lanes() {
    local lane pid status=0
    local -a pids=()
    for (( lane = 0; lane < fault_lanes; lane++ )); do
        ( "$1" "$lane" ) &
        pids+=("$!")
    done
    for pid in "${pids[@]}"; do wait "$pid" || status=$?; done
    return "$status"
}
