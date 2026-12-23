#!/bin/bash
# report.sh RESULTS/MODE [FORMULA...]: steps, disagreements and structural differences. N=lines per list.
# Reads only the JSON files. The archives beside them are untrusted: open them in a guest.
cd "${1:?results directory}" || exit 1; shift
for f in ${@:-*}; do echo "=== $f $(jq -c '{seconds,archive}' $f/done.json) $(jq -s -c 'map("\(.step):\(.exit)")|join(" ")' $f/steps.jsonl)"
jq -s -c '{links:length,probes:([.[]|select(.probe)]|length),both_ok:([.[]|select(.apple_exit==0 and .bald_exit==0)]|length),both_fail:([.[]|select(.apple_exit!=0 and .bald_exit!=0)]|length),shim_errors:([.[]|select(.shim_error)]|length)}' $f/records.jsonl
jq -r 'select(.mode=="capture" and ((.apple_exit==0)!=(.bald_exit==0)) or .shim_error or (.mode=="bald" and .bald_exit!=0 and (.probe|not)))|"  MISMATCH \(.output|.[-60:]) probe=\(.probe) apple=\(.apple_exit) bald=\(.bald_exit) \(.shim_error//"") | \(.bald_stderr[:260]|gsub("\n";" ")) | \(.apple_stderr[:200]|gsub("\n";" "))"' $f/records.jsonl 2>/dev/null | head -${N:-6}
jq -r '.[]|.filetype as $t|.differences|to_entries[]|"  \($t) \(.key): apple=\(.value.apple|tostring|.[:220]) bald=\(.value.bald|tostring|.[:220])"' $f/checks.json | sort | uniq -c | sort -rn | head -${N:-6}
jq -r 'select(.status!="ok")|"  net \(.status) \(.host) \(.reason)"' $f/proxy.jsonl | sort | uniq -c | head -5; done
