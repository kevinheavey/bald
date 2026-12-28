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
| `u128` and `i128` are pairs of `u64` in the runtime | Blood has no 128-bit integers | P |
| A function that takes or returns an iterator or closure, returns `&mut`, or returns a view of a constant or of text made from bytes is written out where it is called. `lib.blood` lists them at the top | Blood has no type for the first two, and lets no view of a constant, of `[]` or of a copy leave a function. It turns no `[u8]` into a `str` without a copy | P |
| A constant with text inside is a function, called once at the start of each function that uses it | Blood's constants hold numbers, not texts | P |
| A Rust standard function becomes Blood's equivalent, and the crate's own code is translated line by line. Nothing is replaced to make it faster. `rs.blood` holds only what Blood lacks or does differently | The result should read as Blood, and its speed should be Blood's | asked for by Bald's author |
| `BTreeMap`, `BTreeSet`, `HashMap` and `HashSet` are Blood's. Iterating over a tree goes through `entries_cloned`, `keys_cloned` or `to_vec_cloned`; over a hash table it is refused | Blood's trees have no iterator that lends. The order of a `HashMap` is random in Rust, so nothing can agree with it | B, P |
| `RefCell<T>` is `T`; `Arc<[T]>` is a copied `Vec` | Blood refuses a change through a view. A program that would panic on a second borrow is refused where the translator can see both borrows | B, P |
| `Debug` of a `char` above 127 uses a table printed by Rust 1.100.0 | Which chars are escaped follows Rust's Unicode tables | R |
| `no_std` is dropped | The tests in the same package need `std`, which only adds names | R |

## Bald's source

Bald is translated as it stands. A construct that the translator can't handle is
the translator's gap, and is refused until that is closed; Bald is not rewritten
for it.

## Refusals

Whatever the translator does not know is an error with the Rust file and line,
and the crate is not done. In particular it refuses:

- a call to a `std` function without a model;
- a `Drop` implementation, `unsafe`, `dyn`, atomics and threads.
  A Blood trap does not unwind, so a destructor would not run after a panic;
- `&mut` stored in a value. The exception is the state of `scan`, when that is a
  `&mut` slice: it is a list and two variables for its bounds.
- `catch_unwind`, other than to ask whether a closure panics, or of a closure
  that can change something outside it. `std.test.run_child` runs the closure in
  a process of its own, because a trap ends the process.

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

A crate is done when nothing but a benchmark was refused, its Blood package builds, and every
Rust test gives the same result in both languages. `#[should_panic]` tests must
also fail with the expected message. The share of functions translated is not
reported as progress.

A crate with refusals is `partial`. What does not reach a refused function is
still built and tested, because that finds wrong translations early.

The crates' own tests only show what they reach, so `mutants.py` changes
operators and numbers in the Rust source and compares every test's verdict
again. The changed crates also show that the comparison can fail.
