# Lean reference linker roadmap

Grow the [executable Lean linker](link-reference.md) from static x86-64
to real C, C++ and Rust programs. In parallel, prove when Bald produces
the same observable results, even when file layouts differ.

## Working independently

Pick up the named stream on current `main`. The milestones below are
starting points. Check what's landed and take the next useful step in
your stream. Keep new code, proofs and differential tests in focused
modules so edits to shared files stay small. If another stream's feature
is missing, exercise your part with a small fixture using today's
interfaces. Integrate as the pieces land.

Push small, tested commits directly to `main` as you go. If `main` moves,
rebase your work onto it, rerun the checks and push normally. Never
force-push. Use the commits and feature docs on `main` to see progress.
No shared checklist or handoff is needed.

## Parallel streams

**1. Static ELF** — Resolve hidden and protected definitions across
regular objects and archives. Extend input support to thin archives,
mergeable strings and constants, and linker-defined symbols. Aim to
link freestanding GCC and Clang programs.

**2. Layout and linker scripts** — Pack multiple input contributions
into one output section, then multiple sections into a load segment.
Prove alignment, permissions and zero-fill survive packing. Feed
[script placement](dyn-script.md) into the same layout engine.

**3. x86-64 relocations and PIC** — Start with two GOTPCREL references
sharing a GOT slot. Add relaxation, then build a static PIE with
[relative relocations](relr-proof.md) that works at different load
biases. This stream owns x86-64 GOT addressing and static PIE.

**4. Dynamic linking** — Construct a shared object exporting one data
symbol and load it with `dlopen`. Extend the [dynamic checks](dyn-proof.md)
to cover Lean's own output. Add imports, dependencies, symbol versions
and PLT binding. Aim for a Lean-linked executable calling a Lean-linked
library. This stream owns dynamic metadata and runtime binding.

**5. TLS and language runtimes** — Start with [TLS layout](dyn-tls-layout.md)
and local-exec access, then add dynamic TLS and libc startup. In parallel,
retain individual live frame records during GC and generate the
[unwind index](link-unwind.md). Exercise Rust and C++ runtimes, including
unwinding.

**6. Architecture support** — Link a minimal static AArch64 executable
with a cross-object call. Extend to instruction pairs and out-of-range
branches. Factor out what the backends share, then tackle RISC-V relaxation.

**7. Rust equivalence** — Connect [translated Rust](link-reference.md#from-translated-rust-to-loaded-bytes)
to the reference for a single fresh link. Start by proving that native
symbol table construction supplies the values assumed by the existing
writer proofs. Continue upstream through placement and input selection.

**8. Incremental equivalence** — Compare [repaired images](link-certificate.md)
with fresh Lean links after each edit. Start with an unchanged caller
whose weak target gains a strong replacement. Extend the
[differential histories](link-history.md) to archive changes, GC, moved
sections and eventually dynamic state.
