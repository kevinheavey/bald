# Ordinary static ELF symbol binding

For one name in a static link, a later strong definition must replace an earlier
weak one. Every live reference must then point to the strong definition,
including references from files visited before the winner. By default a second strong
definition is an error even when both definitions have the same type and size.

Run `python3 scripts/verify-static-bindings.py` on x86-64 Linux with the
repository Rust toolchain, GNU `as`, and
an executable temporary filesystem. This builds
`bald-elf` and checks 300 complete links. `scripts/check-aeneas.sh` and
`scripts/check-crates-aeneas.py /path/to/aeneas resolve-binding` check the proofs. Use `--linker PATH` to run the
complete links against an existing executable.

## What Lean proves

Given the occurrences of one name in direct input order, the production
shard's definition selection and reference observation preserve the following
rules after every prefix.

| Input observed so far | Required resolver state or event |
| --- | --- |
| At least one strong section definition | The winner is the first strong definition, identified by both file and symbol index. Every subsequent strong definition retains that winner. The selector returns a collision for reporting exactly when duplicate definitions are disallowed. |
| Only weak section definitions | The first weak definition wins. This tie break is Bald's direct-input ordering rule. |
| Strong undefined references | The resolver retains the first demanding file, independently of the winner. |
| References and no definitions | The resolver has a zero value before layout. It classifies the name as unbound weak exactly when no strong reference has appeared. |

Two proofs over the translated Rust give this. [LinkBindingRefines](link-binding-mir.md)
covers `select` and the fold over any number of definitions, with both values of the
LLD duplicate and allow-multiple-definition settings. It leaves the recorded
demand alone. [ReferenceState](../verification/aeneas/ReferenceState.lean) covers
the empty state and `observe_reference`, including its repeated-reference fast
path. Any run of references changes only the demand and the TLS record, so the two
results hold together for a stream that mixes both kinds. That last step is an
argument about the two theorems and has no Lean proof of its own. File and symbol
indices range over their production widths, with the three reserved
strong-reference encodings excluded from demanding file indices.

The reference proof uses GNU reference handling. Both assume the shard supplies occurrences of
one ordinary, unversioned, default-visible name in input order, with non-TLS
section definitions and untyped references. For direct objects in this order,
the incoming object never loaded before the incumbent. The history callback
can inspect the displaced winner but cannot mutate it. GNU reference handling
does not consult the side table used for LLD's type precedence.

## What the complete links check

The client contains a live PC-relative reference to `target`. Its binding is
either weak or strong. Two more objects independently supply an absent name,
a weak reference, a strong reference, a weak definition, or a strong
definition. The runner enumerates all six object orders for each combination.
It checks the assembled inputs' bindings and PC32 relocation records.

The two possible providers place distinct bytes at distinct addresses.
The checker computes the expected address from the requested section bases,
input sizes and order. It checks the output symbol, all relocated code and
data bytes, and the load mappings. Linux then executes the image. The client
reads the winning byte and exits with its value, or exits with zero if the
address is zero. Extra references in the data section must also resolve to
the same address. Duplicate definitions must produce an error naming both
providers. A missing symbol with a strong reference must produce an error
naming the symbol and a demanding object. Each rejection must leave the fresh
output path absent.

| Outcome | Links |
| --- | ---: |
| Defined winner, executable ran | 180 |
| Unresolved weak, executable returned zero | 24 |
| Undefined strong rejection | 84 |
| Duplicate strong rejection | 12 |

As a sensitivity check, changing the production selector to keep an early weak
definition over a later strong one failed the rank invariant. The linker
built with that change put the weak provider's address (`0x405001`) in the
client instruction. The complete-link checker required the strong provider's
address (`0x405007`) and rejected the image.

The induction starts after name grouping. The finite executable checks exercise
parsing, grouping, diagnostic emission, layout and relocation together. A
general proof of those stages remains open. This milestone covers ordinary
direct objects. The 300 links above exercise the default GNU mode. The
[LLD duplicate-option checks](elf-command-line-interactions.md#lld-duplicate-definition-options)
exercise permissive and rejecting links through the ELF LLD driver. Archives,
shared objects, COMMON, COMDAT, TLS, symbol versions, and visibility overrides
need their own rules. The relocation arithmetic proof and its wider range of
addends and layouts are described in [the PC32 milestone](static-pc32.md).
