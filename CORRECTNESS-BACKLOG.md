# Correctness discovery backlog

No confirmed fixes remain open from the 2026-08-22 ELF shared-object audit.
The reference-policy differences below remain deferred; the next campaigns are
investigations, not established defects.

## Next discovery campaigns

- Build a valid DSO product matrix over unversioned/default/non-default
  symbols; FUNC/OBJECT/TLS/IFUNC; strong/weak/protected definitions; PIE,
  non-PIE and shared consumers; SONAME/path forms; and positional
  `--as-needed`. Compare runtime plus normalized dynsym/version metadata.
- Add the same deterministic mutation approach for relocatable ELF inputs:
  section/symbol/string contracts, extended indices, relocation link/info and
  entry sizes, COMDAT groups, compressed sections and merge strings.
- Add an archive extraction matrix covering GNU/BSD names, 32/64-bit symbol
  indices, thin members, duplicate definitions, cycles and malformed indexes.
- Port high-value valid cases to AArch64 and RISC-V after x86-64 triage. Parser
  invariants are shared; architecture-specific relocation and flag products are
  not.
- Keep crash fuzzing, semantic generation and deterministic mutation as three
  distinct layers. A clean crash fuzzer is not evidence of GNU-compatible
  acceptance or output metadata.

## Reference splits and intentional deferrals

These remain recorded but are not fix commitments:

- A section-name-less DSO is accepted by LLD and Bald but rejected by GNU.
  ELF permits `SHN_UNDEF` when section names are absent, so accepting it is not
  a Bald defect.
- `EI_VERSION=0`, an empty SONAME, short versym data, several section-size
  remainders, and some verdef aux/link corruptions produce GNU/LLD disagreement.
  Prefer a clear error where it prevents a broken output, but do not claim
  reference consensus.
- GNU and LLD ignore a corrupt `.dynamic` `sh_link` and recover strings through
  dynamic tags; Bald follows the section link and rejects the dependency.
  The input violates the section contract, so compatibility lenience is low
  priority.
- LLD timed out on the deliberately overlapping `verdef-next-one` chain while
  GNU and Bald rejected it. That is not a Bald issue.
- All three linkers reject the synthetic section-header-less DSO as a link
  input even though the runtime image remains loadable. This is a shared
  feature gap, not a differential regression.

## Completed ELF audit

All six findings are fixed:

| IDs | Repair |
| --- | --- |
| ELF-001–002 | Versioned COPY symbol identity and exact no-SONAME dependency paths. |
| ELF-003–005 | ELF section-header and DSO symbol-table contracts; checked dynamic string offsets. |
| ELF-006 | Version-table entry sizes, defined-symbol version lookup and bounded verdef graph edges. |

Reproduce the 46-case differential audit with
[`scripts/audit-dso-compat.py`](scripts/audit-dso-compat.py) after building Bald:

```sh
cargo build --release -p bald
scripts/audit-dso-compat.py --keep --all
```

The historical batch reports and original findings are retained in Git at
`ae14da40:CORRECTNESS-BACKLOG.md`. Their temporary report paths are not durable
artifacts; use the audit runner to obtain fresh diagnostics and fixtures.
