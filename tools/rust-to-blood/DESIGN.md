# Rust to Blood translator: design

The tool translates Bald's crates, and only those, to
[Blood](https://github.com/anomalyco/blood). It is an independent
implementation under Bald's MIT licence. No other Rust to Blood translator,
its documentation or its output was consulted.

Sources are named in brackets below: **B** the Blood repository, `blood guide`
and the files installed with Blood 0.0.25; **R** rustc 1.100.0's sources, documentation
and output; **P** a probe program compiled and run with Blood 0.0.25;
**C** the Bald repository.

## Versions

- **Blood 0.0.25**, the newest tag. 0.0.24 wrongly refuses some programs with
  `view_escapes`; 0.0.25 is that release with five fixes and no new breaking
  change [B: release notes]. 0.0.23 would need the 0.0.24 migration later.
- **rustc 1.100.0**, the version Bald pins, with its `rustc-dev` component. The
  unstable compiler API is enabled by `RUSTC_BOOTSTRAP=1` in this directory
  only, so the front end and the reference build are the same compiler and no
  nightly is needed [R].

## Pipeline

1. A rustc driver compiles one crate with `cfg(test)`. Its integration tests
   and benchmarks are appended as modules, with `extern crate self` giving them
   the crate's public name. They therefore see the library with `cfg(test)`
   on, which `cargo test` does not do.
2. Starting from the crate's functions, tests and benchmarks, it walks typed
   THIR and translates each function once for each set of type arguments.
3. It writes one Blood package per crate: `lib.blood`, the runtime
   `rs.blood` and a `main` that runs one test or benchmark by name.
4. `check.py` builds that package, runs every test in its own process and
   compares the result with `cargo test --profile ci-test`.

## Decisions

| Decision | Why | Sources |
|---|---|---|
| Translate THIR | Types are resolved, and adjustments, overloaded operators and evaluation order are explicit, while `if`, `match`, loops and names survive | R |
| Translate each instance separately | Blood has no const generics, associated types or stored capturing closures. An instance also resolves every trait call | B, P |
| `@overflow(wrap)` on each function | Bald's release profile has no overflow checks. Under this attribute `+ - *` wrap, shifts mask the count, and division by zero and `MIN / -1` still trap, as in Rust | B, C, P |
| A shared reference to a small `Copy` value is the value | It cannot change while it is borrowed, so only its address differs, and address comparison is refused | R |
| Other shared references are Blood views; `&mut` is a `mut` parameter or a name for a place | Blood has no `mut` reference values | B, P |
| A pattern that binds `&mut` into an enum moves the value out and puts it back on every exit | Blood's `match` cannot change its scrutinee. If an exit is missed, Blood's checker refuses the program | B, P |
| Iterator chains become loops where they are consumed; an iterator that is stored keeps its position in locals | Blood cannot store a capturing closure. A closure in a loop can still change its captures | B, P |
| A panic is a failed `assert` under `RecordAsserts` | It ends the process with a failure and prints the message, in release builds too, without a `needs` clause on every caller | B, P |
| `u128` is a pair of `u64` in the runtime | Blood has no 128-bit integers | P |

## Refusals

Whatever the translator does not know is an error with the Rust file and line,
and the crate is not done. In particular it refuses:

- a call to a `std` function without a model;
- a `Drop` implementation, `catch_unwind`, `unsafe`, `dyn`, atomics and threads.
  A Blood trap does not unwind, so a destructor would not run after a panic;
- `&mut` stored in a value or returned.

Blood's own checker is a second barrier: a wrong ownership choice in the
translator is a build failure, not a wrong program.

## Rejected alternatives

- **Source text or `syn`.** It would need its own type inference and trait
  resolution.
- **MIR.** Drops, unwinding and order would be exact, and generic bodies of
  other crates are available. But structure and names have to be recovered,
  references would become raw pointers, and Blood's `std.Unsafe` would appear in
  every signature [B: `std/ffi/ptr.blood`]. The output would not be readable. It
  remains the fallback for the crates that use raw memory.
- **Keeping Rust generics as Blood generics.** Blood's traits differ in
  coherence, defaults and associated types, so each use would need a proof
  that both languages choose the same implementation.
- **Translating `std`.** The runtime is to be written here, and `std`'s
  collections rest on raw memory.
- **Evaluating iterator chains into vectors.** It changes when closures run and
  adds allocations.

## What counts as done

A crate is done when nothing was refused, its Blood package builds, and every
Rust test gives the same result in both languages. `#[should_panic]` tests must
also fail with the expected message. The share of functions translated is not
reported as progress.
