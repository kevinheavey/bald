# Review type 21 debug relocations offline

Use Linux x86-64, Python 3.11+, pyelftools 0.32 or 0.33, GNU readelf and
zstandard for store blobs. The tests also use gcc, g++ and GNU ld.

```sh
tool=scripts/gentoo-corpus/debug/inspect_debug_reloc.py
python3 scripts/gentoo-corpus/debug/test_inspect_debug_reloc.py
tmp=$(mktemp -d)
printf '__thread int x;\n' | gcc -x c -c -g -O0 -fPIC -o "$tmp/tls.o" -
readelf -Wr "$tmp/tls.o"
readelf -wN -wi --dwarf-depth=1 "$tmp/tls.o"
python3 "$tool" "$tmp/tls.o"
```

For net-libs/libnsl-2.0.1 and sci-libs/fplll-5.5.0 set STORE to the local
capture store and NSL and FPLLL to the two ld-capture JSON records.
This Bash example scans recorded .o inputs, including any startup objects.
Use the approved owner map to distinguish package objects. For other names
or a known failing digest, pass the store blob directly.

```bash
set -euo pipefail
tool=scripts/gentoo-corpus/debug/inspect_debug_reloc.py
for record in "$NSL" "$FPLLL"; do
    hashes=$(jq -er '[.inputs[] | select(.path | endswith(".o")) | .sha256] | unique[]' "$record")
    while read -r sha; do
        [[ $sha =~ ^[0-9a-f]{64}$ ]]
        python3 "$tool" "$STORE/${sha:0:2}/$sha.zst" || failed=1
    done <<< "$hashes"
done
exit "${failed:-0}"
```

Match JSON lines by raw SHA-256. Exit 1 means at least one unresolved
object. Exit 0 means classification completed. Neither authorizes release.

* `ordinary` means normal pyelftools and GNU readelf agree on CU offsets,
  compile-unit tags and ordered producers with -g and final -O0.
* `tls_reader_gap` requires the exact pyelftools failure and x86-64
  R_X86_64_DTPOFF32 at a GCC TLS location operand. A private copy changes
  just those relocation types to NONE to check CU structure. GNU readelf
  reads the original bytes. Its exact type 21 warning is reported. This
  does not verify linked TLS values or all DWARF semantics.
* `unresolved` includes missing debug data, unexpected diagnostics, reader
  disagreement and unsupported encodings. Investigate separately.

Keep both rejected cases quarantined. At Gentoo29Pack
013dc4b764abc535655b65f12fcc5867e778d9f8 the normal read fails. At
Gentoo29Validate e2ce5bdd09deaf49abec9f53256d8cef97f4952f even the
GNU readelf 2.44 warning blocks validation. Require the full normal gates,
including producer coverage, input integrity and identical replay, before
inclusion. The public reference is gentoo-debug/recovery-20261229-b/w001/part-01
at kheavey/gentoo-linker-corpus ccdc15369331c3f30017552b19ee2e2250848f6e
with release sources d816a027f196fc4fa25e17e3fa50815deac0e394.
