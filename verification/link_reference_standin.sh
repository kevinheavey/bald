#!/bin/bash
# Stand-in for bald in our test suites: asks the claim about whole links about each command, then links. A test binary that runs by itself takes
# its linker from CARGO_BIN_EXE_bald. SURVEY is the compiled LinkReferenceCoveredMain, SURVEY_BALD the real linker and SURVEY_LOG gets a line for
# each link: the status, the answer, the stages, the reasons and the command.
case "$1" in --version | -v | --help | cache | "") exec -a "$0" "$SURVEY_BALD" "$@" ;; esac
answer=$(timeout 40 "$SURVEY" "$@" 2>/dev/null | tail -1)
[ -n "$answer" ] || answer=$'error\t\tno answer'
(exec -a "$0" "$SURVEY_BALD" "$@")
status=$?
printf '%s\t%s\t%s\n' "$status" "$answer" "$(printf '%q ' "$@" | cut -c1-600 | tr '\t\n' '  ')" >>"$SURVEY_LOG"
exit $status
