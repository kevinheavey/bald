# Correctness discovery backlog

The ELF shared-object audit has no open findings. The items below are
investigations and deferred reference differences, not known bugs.

## Next discovery campaigns

- Build a valid DSO product matrix over unversioned/default/non-default
  symbols; FUNC/OBJECT/TLS/IFUNC; strong/weak/protected definitions; PIE,
  non-PIE and shared consumers; SONAME/path forms; and positional
  `--as-needed`. Compare runtime behavior plus normalized dynsym/version
  metadata.
- Apply the same deterministic mutation approach to relocatable ELF inputs:
  section/symbol/string contracts, extended indices, relocation link/info and
  entry sizes, COMDAT groups, compressed sections and merge strings.
- Add an archive extraction matrix covering GNU/BSD names, 32/64-bit symbol
  indices, thin members, duplicate definitions, cycles and malformed indexes.
- Port high-value valid cases to AArch64 and RISC-V after x86-64 triage.
  Parser invariants are shared; architecture-specific relocation and flag
  products are not.
- Keep crash fuzzing, semantic generation and deterministic mutation as
  separate layers. A clean crash fuzzer says nothing about GNU-compatible
  acceptance or output metadata.

## Reference splits (not fix commitments)

- A DSO without section names is accepted by LLD and Bald and rejected by GNU.
  ELF permits `SHN_UNDEF` when section names are absent, so Bald is correct.
- `EI_VERSION=0`, an empty SONAME, short versym data, several section-size
  remainders and some verdef aux/link corruptions split GNU and LLD. Prefer a
  clear error where it prevents a broken output, but do not claim reference
  consensus.
- GNU and LLD ignore a corrupt `.dynamic` `sh_link` and recover strings
  through dynamic tags; Bald follows the section link and rejects the
  dependency. The input violates the section contract, so lenience is low
  priority.
- LLD times out on the overlapping `verdef-next-one` chain; GNU and Bald
  reject it.
- All three linkers reject a section-header-less DSO as link input although
  the runtime image loads. This is a shared feature gap.

## ELF shared-object audit

All six findings of the 46-case differential audit are fixed:

| IDs | Repair |
| --- | --- |
| ELF-001–002 | Versioned COPY symbol identity and exact no-SONAME dependency paths. |
| ELF-003–005 | ELF section-header and DSO symbol-table contracts; checked dynamic string offsets. |
| ELF-006 | Version-table entry sizes, defined-symbol version lookup and bounded verdef graph edges. |

Rerun it with [`scripts/audit-dso-compat.py`](scripts/audit-dso-compat.py)
after building Bald:

```sh
cargo build --release -p bald
scripts/audit-dso-compat.py --keep --all
```

The original findings are in Git at `b4031c1d:CORRECTNESS-BACKLOG.md`; the
runner regenerates diagnostics and fixtures.
