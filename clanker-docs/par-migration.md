# Migrating to `bald-par` (parallel work and blocking, kept apart)

Why: a Rayon worker that waits inside `join` runs other queued jobs. If it
waits while holding something others block on (an initializing `OnceLock`, a
`Mutex`), a job that blocks on the same thing never returns: the link hangs
at 0% CPU. `crates/bald-par` makes that fail to compile: parallel work needs
a `Par`, and blocking takes only `Send` closures, which cannot capture one.
`clippy.toml` bans Rayon's entry points and the `std::sync` locks.

Status (2026-12-12): both phases are complete. Phase A converted every
crate's insides; Phase B threaded `par: &Par` from the real roots down to
every parallel site, and the transitional `bald_par::temp_root` is deleted.
The tables and rules below are how new code is written; the notes record
what the migration found.

## Rules for new code

- A function that starts parallel work, or calls one that does, takes
  `par: &Par` (first, after `self`), even if it runs in parallel only above
  a threshold or on one branch. Its callers pass theirs; a public function
  gains the parameter and every caller in the workspace (`src`, `tests`,
  `benches`, `examples`, `fuzz/`) is updated. There is no other way to get
  one outside a real root.
- Inside a parallel closure, get a `par` from the `*_par` adapters or the
  `join`/`scope` closures' argument (see below).
- Trait methods, callback types and `fn` pointers that run parallel work
  take `&Par` (a non-`Send` `&dyn Fn`/`impl Fn` may capture it instead).
- A real root is where a link, a pool or a test starts parallel work: a
  binary's `main`, `bald_execution::install`, the code that builds and
  installs a pool, work started on a fresh `std::thread`. There:
  `Par::install(&pool, |par| ..)`, `Par::enter(|par| ..)`, `Par::broadcast`
  or `Par::spawn_on`, under
  `#[expect(clippy::disallowed_methods, reason = "a root: <where and why>")]`
  (on the function, or on the `let` holding the result: attributes on
  expressions do not take). Keep roots rare; a new one needs a reason that
  is true.
- Tests (unit `#[cfg(test)]` modules, `tests/`, benches, `fuzz/`) start
  roots with `bald_test_support_par::{par, install, broadcast}`; add
  `bald-test-support-par.workspace = true` under `[dev-dependencies]`.
- Locks: only `bald_par`'s (table below); their closures are `Send` and
  cannot start parallel work.

## Phase A: convert a crate's insides, keep its public API

Every public item keeps its signature (types and functions other crates
use). Inside, everything converts:

### Parallel iterators and fork/join

| Was | Now |
|---|---|
| `x.par_iter()` | `par.iter(&x)` (`par.iter(x)` when `x` is already a reference or slice) |
| `x.par_iter_mut()` | `par.iter_mut(&mut x)` |
| `x.into_par_iter()` / `(0..n).into_par_iter()` | `par.into_iter(x)` / `par.into_iter(0..n)` |
| `x.par_chunks(n)` / `_mut` / `_exact` / `_exact_mut` | `par.chunks(&x, n)` / `par.chunks_mut(&mut x, n)` / ... |
| `x.par_windows(n)`, `x.par_chunk_by_mut(f)` | `par.windows(&x, n)`, `par.chunk_by_mut(&mut x, f)` |
| `x.par_sort_unstable_by_key(k)` (and the other sorts) | `par.sort_unstable_by_key(&mut x, k)` |
| `v.par_extend(items)` | `par.extend(&mut v, items)` |
| `iter.par_bridge()` | `par.bridge(iter)` |
| `rayon::join(a, b)` | `par.join(\|par\| a(..), \|par\| b(..))` |
| `rayon::scope(\|s\| s.spawn(\|s\| ..))` | `par.scope(\|par, s\| s.spawn(\|par, s\| ..))` (also `in_place_scope`, `scope_fifo`) |
| `rayon::spawn(f)` | `par.spawn(\|par\| f())` |
| `pool.install(f)` inside parallel work | `par.install_in(&pool, \|par\| f())` |

Everything after the entry point stays: `.with_min_len(..)`, `.zip(..)`,
`.map(..)`, `.fold(..)`, `.reduce(..)`, `.collect()`. Keep `rayon::prelude::*`
(or the specific `rayon::iter` traits) imported for those adapters, and keep
the crate's `rayon` dependency for them. Keep every `with_min_len`, chunk
size and threshold exactly: behaviour and performance must not change.

A closure Rayon runs on another worker cannot capture `par` (it is not
`Send`/`Sync`; the compiler says "`*const ()` cannot be shared between
threads safely"). When such a closure starts parallel work of its own, use
the `bald_par::ParIteratorExt` adapters, which pass it a fresh one:
`.map_par(|par, item| ..)`, `.filter_map_par`, `.flat_map_iter_par`,
`.for_each_par`, `.try_for_each_par`, `.for_each_init_par`. `join` and
`scope` closures already receive one.

### Where `par` came from in Phase A

Phase A kept public signatures, so a public function that needed a `Par`
and received none made a transitional root, `bald_par::temp_root`, around
the smallest region that needed it; Phase B replaced each with a
parameter and deleted the function. Private functions took `par: &Par`
from the start. Mentions of `temp_root` below are history.

### Locks

| Was | Now |
|---|---|
| `std::sync::OnceLock<T>` | `bald_par::Once<T>` (same `new`, `get`, `set`, `get_or_init`, `get_mut`, `take`, `into_inner`, `wait`, `From`, `Default`, `Clone`, `Debug`) |
| `std::sync::LazyLock<T>` | `bald_par::Lazy<T>` (`Lazy::new(..)`, deref, `Lazy::force`) |
| `std::sync::Once` / `call_once` | `bald_par::OnceFlag` / `call_once(\|\| ..)` (it poisons like `std::sync::Once`; `Once<()>` does not) |
| `std::sync::Mutex<T>` | `bald_par::Mutex<T>`: `m.with(\|value\| ..)` returns the closure's result; `try_with`, `get_mut`, `into_inner`; poisoning is taken over, so drop `.unwrap()` / `unwrap_or_else(PoisonError::into_inner)` |
| `Condvar::wait_while(guard, cond)` | `bald_par::Condvar::wait_while(&mutex, cond, \|value\| ..)` |

`Once::get_or_init`'s initializer and `Mutex::with`'s closure must be
`Send`. That is the point: they cannot capture `par`, so they cannot start
parallel work. When one does today:

- an initializer that builds in parallel and runs outside any parallel
  region: build the value first (with `par`), then `cell.set(value)`; or
- an initializer that may race, whose work is idempotent or cheap: use
  `bald_par::RaceOnce` (`get_or_init(par, |par| ..)` never waits); or
- report it if neither fits.

A closure that captures something not `Send` (an `Rc`, a `RefCell`
borrow, a raw pointer) needs restructuring: copy out what it needs first,
or move the non-`Send` work outside the lock. Code that held a
`MutexGuard` across several statements moves them into the closure; a
private helper that returned a guard takes a closure instead.

### Patterns found along the way

- `std::sync::Barrier` is `bald_par::Barrier` (`new(n)`, `wait()` returns
  whether this caller is the leader).
- An initializer that captures something not `Sync` (a `&self` holding a
  `Cell`), outside parallel code: `if cell.get().is_none() { let value =
  build(); let _ = cell.set(value); }` then `cell.get()` (or `cell.wait()`).
  Racing callers each build once and the first value stored wins.
- A struct that held a `MutexGuard` for a whole scope (tests serializing
  on a lock): hold a token instead, taken with
  `Condvar::wait_while(&busy, |busy| *busy, |busy| *busy = true)` and given
  back in its `Drop` (`busy.with(|busy| *busy = false); condvar.notify_one()`).
- A crate whose only use of `bald-par` is in tests takes it, and
  `bald-test-support-par`, under `[dev-dependencies]`.
- A test that drives crates.io Rayon (an embedding host's own pool) is
  banned too, since both crates are named `rayon`: mark that call with
  `#[expect(clippy::disallowed_methods, reason = "...")]`.
- A crate pushed over `scripts/check-crate-size.py`'s limit by the
  conversion: report it; do not split crates.

- `map_par` keeps an indexed iterator indexed, so `zip`, `enumerate`,
  `collect_into_vec` and `par_collect_ok` can follow it. `filter_map_par`
  and `flat_map_iter_par` are not indexed, as in Rayon.
- A `Condvar::wait` loop (`while !ready { guard = cv.wait(guard) }`) is
  `condvar.wait_while(&mutex, |state| !state.ready, |_| ())`.
- A public function with several parallel sites: a public wrapper that
  makes the `temp_root` and a private `name_in(par, ..)` that does the work.
  If the extra `par` parameter trips `too_many_arguments`, add
  `#[expect(clippy::too_many_arguments, reason = "...")]`.
- Benches are clippy targets too: their roots use `bald_test_support_par`.
- A site you must leave for a central decision keeps the crate clean with
  `#[expect(clippy::disallowed_methods, reason = "Phase A: unconverted: <why>")]`
  (or `disallowed_types`), and goes in the report.

- Run clippy one crate at a time: with several `-p` flags, a crate that
  fails hides the batch crates that depend on it. A crate's tests, benches
  and bins are reported only once its lib is clean.
- Put `temp_root` around the branch that runs in parallel, not a serial
  fallback too: it panics inside a blocking section even when the work
  would have run serially.
- A callback API that gives its closures no `Par` (`bald_join::join`, a boxed
  callback called later): a `temp_root` inside the closure, for Phase B.
- A lock held across a callback that does parallel work: take what the
  callback needs out of the lock, call it, then lock again to store the
  result (overlapping callers may both compute; the result must not
  depend on who wins).
- A process-wide serializer whose turn spans parallel work (the LTO plugin
  session, LLVM's set-up) is a `bald_par::Turnstile`, with a comment saying
  why no task of the holder's work can wait for it.
- `Definitions::iter` and other walks that fill in parallel cannot run
  inside a `Once` initializer or `Mutex::with`: fill first, or use `RaceOnce`.

- An `#[expect]` on a function parameter does not take: put it on the
  function. A std lock that must stay for now (a public signature names
  it) is best a private `type` alias under one
  `#[expect(clippy::disallowed_types, reason = "Phase A: unconverted: ...")]`,
  which covers every use.

- Another crate's public std `OnceLock` field, while that crate is not
  converted yet: build it with `Default::default()` rather than naming the
  banned type (it becomes a `bald_par::Once`, also `Default`, later).
- A lock held across parallel work on a value it guards: keep the value in
  an `Arc`, clone the `Arc` under the lock, and work outside it.
- `rayon::broadcast` (to the current pool) is `par.broadcast_current(..)`.
- The guide's rule wins over AGENTS.md's pre-commit list here: check your
  crates with `cargo clippy --no-deps -p <crate>`, never the workspace.

- `map_init` whose closure starts parallel work: `.map_init_par(init,
  |par, scratch, item| ..)` (indexed when the input is).
- A slice behind an `Arc<Vec<_>>`: `par.iter(x.as_slice())`.
- `#[expect(clippy::disallowed_types)]` also takes on a struct field and on
  a struct-literal field initializer.
- Finish a crate's `Cargo.toml` (the `bald-par` dependency) before
  linting anything that depends on it.

- `flat_map(|x| x.par_iter()..)` becomes
  `.map_par(|par, x| par.iter(..)..).flatten()`.
- Swapping `x.par_iter()` for `par.iter(..)` can leave
  `IntoParallelRefIterator as _`-style imports unused, a hard error here.
- A public function that other crates call from inside parallel closures
  still gets a `temp_root` in Phase A; Phase B gives it a `par` parameter.

## Phase B: replace each `temp_root` with a `par: &Par` parameter (done)

Finished 2026-12-12 with the PE driver (`bald_pe_driver::link`,
`bald_pe_driver_relink::relink::{try_relink, try_selected}` take `par`).
How it ran:

Phase B worked in waves from the bottom of the dependency graph up. A wave
converts the crates that still hold `temp_root` but whose dependencies hold
none. Converting a crate can move a `temp_root` into a caller in a crate
higher up, which a later wave converts. The rule: a function that starts
parallel work, or calls one that does, takes `par: &Par`.

- Remove every `bald_par::temp_root(|par| BODY)` in your crates: `BODY`
  stays, and the enclosing function takes `par: &bald_par::Par` (or
  `par: &Par` with `use bald_par::Par`). Put the parameter first, after
  `self`. A function that only sometimes runs parallel work (above a
  threshold, on one branch) still takes it.
- Thread the parameter up through the crate's private functions to its
  public ones. A public function gains the parameter too; then update
  every caller in the workspace, including other crates' `src`, `tests`,
  `benches`, `examples` and `fuzz/`.
  - A caller with a `par` in scope passes it. That includes a `join` or
    `scope` closure's `par` and a `*_par` adapter's `par`. Inside a plain
    parallel closure (`.map(..)`, `.for_each(..)`), switch to the `*_par`
    adapter to get one; do not add a `temp_root` there.
  - A caller in another crate with no `par` in scope wraps the call:
    `bald_par::temp_root(|par| f(par, ..))`, around the smallest region.
    The wave that converts that crate removes it.
  - A caller in your own crate with no `par` in scope takes the parameter
    too (keep threading up).
  - Tests, benches and examples use `bald_test_support_par::par(|par| ..)`,
    or `install` when they build a pool.
- A caller inside a `Send` closure (a `Once`/`Lazy` initializer or a
  `Mutex::with` body) cannot get a `par`: that is the hazard itself. Build
  the value outside the cell and `set` it, use a `RaceOnce`, or move the
  parallel work out of the lock, and report it.
- Trait methods and callback types (`Box<dyn Fn(..)>`) that run parallel
  work gain a `&Par` parameter; update every implementation and caller.
- A function that runs on a fresh `std::thread` (not a Rayon worker) and
  needs a `par` is a real root: `Par::enter` under the `#[expect]`, with
  the reason.
- Signatures change, so note each published crate whose public API
  changed; its version is bumped when the migration lands.
- Behaviour and performance stay the same.

### Phase B: answers from wave 1

- When a caller in another crate calls inside a loop, a wrapping `temp_root`
  may sit in the loop: it is a thread-local check, and that crate's wave
  removes it. Prefer wrapping the whole loop when that is no larger a
  region. Widen an existing `temp_root` in the caller to cover a new call
  rather than adding a second beside it.
- A function with a deliberately serial twin (`parse_serial`, for links
  that have not forked yet) keeps the twin; a shared helper may take
  `Option<&Par>`, `None` being the serial walk.
- A wrapper now also covers a serial path that Phase A left outside its
  `temp_root` (`bald_join` with `serial == true`). That is expected: in
  the end every caller has a `par`, and a serial path inside a lock still
  fails the check, which is the point.
- A `&dyn Fn` or `impl Fn` callback with no `Send` bound may capture `par`;
  only `Send` callbacks need a `&Par` parameter.
- `for_each_par`, `try_for_each_par` and the other `*_par` adapters need
  `use bald_par::ParIteratorExt`.
- `fuzz/` is outside the workspace: its targets use
  `bald_test_support_par::par` like tests.
- Crates over the 1,000-line limit: report them, do not split them.
- `cfg(windows)` and `cfg(target_os = "macos")` code is not linted on
  Linux. The coordinator checks each wave with
  `cargo clippy --target x86_64-pc-windows-gnu` and
  `--target aarch64-apple-darwin`; convert such code by reading it.

### Phase B: notes from rounds 6-12

- Callbacks that run outside their owner's lock take `&Par` from the code
  that runs them: `OutputTransaction::after_publish`'s record and the
  `ArtifactCheck` (`publish`/`commit` take `par`), `InputContext::defer`
  jobs (`run_deferred(par)`), `with_retention`'s closures, settle's `Keep`,
  `Localized`, `EarlyBody`, `Shadow::prepare`, `ResizeProof::permits`.
- A closure that captures `par` and is then used in a parallel adapter,
  a `join` arm or a `scope.spawn` cannot compile: give the closure a
  `par: &Par` parameter and pass the adapter's (`map_par`, `|par| ..`).
  A `join(|_| ..)` arm whose body now uses `par` becomes `|par| ..`.
- A plain `fn` pointer that needs a `Par` takes `&Par` as its first
  argument, and whatever stores it carries the `&Par` too when its caller
  has none (`Target::for_link(frontend, detect, par)`).
- Work on a `std::thread` (`bald_execution::threads::scope`, a stack-size
  thread, `std::thread::scope`) is a real root: put the `#[expect]` on the
  `let` that holds `Par::enter`'s result (lint attributes on expressions do
  not take). The command-line root is `bald_execution::install`, whose
  operation gets the `Par`.
- Unwrapping `temp_root(|par| -> T { ..; Ok(()) })?` leaves the body's `?`
  and `return` at function level: equivalent when the closure was the
  function's tail or ended in `?` with the same error type; otherwise check.
- An edition-2024 `-> impl Iterator + '_` method gaining `par` needs
  `+ use<'s>`; a `pub fn f(par, x: T<'_>) -> U<'_>` needs a named lifetime.
- Tests whose roots capture a `std::cell::OnceCell` or a non-`Send` iterator
  wrap the whole test body in one root, or add `+ Send` to the helper's
  `impl Iterator` parameter.
- `fuzz/` cannot be built from a worktree nested in the main checkout (cargo
  finds the parent workspace): convert its targets by reading.

### Phase B: notes from rounds 13-19 (the top of the ELF, Mach-O and Wasm drivers)

- A closure that captured `par` and is handed to something that runs it
  elsewhere (`Par::install(pool, ..)`, `par.install_in`, `bald_pool::install_one_shot`,
  a `join`/`scope` arm, `schedule::sized`) gets a `par: &Par` parameter and is
  passed by name: `Some(pool) => Par::install(pool, run), None => run(par)`.
  A `|_| f()` arm whose `f` now needs a `Par` becomes `f` or `|par| f(par)`.
- A helper that installs a pool for a callback (`install_one_shot`,
  `schedule::sized`) passes the pool's `Par` to it: the callback type is
  `FnOnce(&Par) -> R + Send`.
- `bald_execution::install(|_| temp_root(|par| ..))` is `install(|par| ..)`.
- Backend traits (`NativeBackend::link`, `rejected_elf_inputs`, `wasm`) take
  `par: &Par` after `self`; an implementation whose callee still holds
  `temp_root`s (another agent's crate) takes `_par` or `|_: &Par|` until
  that callee converts.
- A `dyn Fn(..) + Sync` callback that workers call (`on_parsed` in
  `bald-resolve-extract`) takes `&Par` first; its callers pass their scope's
  or adapter's `par`. When the longer type trips `type_complexity`, name it
  with an alias that keeps the object lifetime (`type OnParsed<'a, 'link> =
  dyn Fn(&Par, ..) + Sync + 'a`): an alias without `+ 'a` defaults to `'static`.
- fn-pointer types threaded to the top (`WasmLink`, `InputProbe`) take `&Par`
  first, like any plain `fn` pointer.
- The binaries' `main` is the real root: `#[expect(clippy::disallowed_methods,
  reason = "a root: ...")]` on `fn main` and `bald_par::Par::enter(|par| ..)`
  around the call that runs the link (`main_with_version`, the Wasm one-shot).
- A root that only moved work into the global pool from outside it
  (`Par::enter(|par| par.scope(|_, _| run()))`) needs no root once a caller
  passes `par`: `par.scope(|par, _| run(par))`.
- The script that adds `par` to every function holding a `temp_root` gives a
  `cfg(not(unix))` twin its parameter but not that twin's caller, which Linux
  does not compile. `cargo clippy --no-deps --no-default-features --target
  aarch64-apple-darwin` (and `x86_64-pc-windows-gnu`) runs here: without
  `--no-default-features` the LTO helper's build script refuses to cross-compile.

## Rules (Phase A, historical)

- Do not change any public signature, and do not edit crates outside your
  batch. A public item that exposes a `std::sync` lock or a Rayon type, or a
  change that only another crate's edit could compile, goes in the report.
- `Par::enter`, `Par::install`, `Par::broadcast` only at real roots, each
  with the `#[expect]`; everything else threaded `par` or used `temp_root`.
- Add `bald-par.workspace = true` to the crate's `[dependencies]`.
- Behaviour and performance stay the same. Rustfmt (`cargo fmt -p ..`).
- Done when `cargo clippy -p <crate> --all-targets` reports nothing for the
  crate (no `disallowed_methods`/`disallowed_types`, no other lint) and its
  unit tests pass.

## Phase A measurements (2026-12-11, merged with main 99478c9039)

- Cross-arch fresh links match main byte for byte; all 18 relinks are
  identical and run under qemu.
- The workspace suite fails only four tests, which also fail on main.
- Large links are unchanged (clang, chrome, firefox, libmergedlo, godot and
  blender README links; zed-debug and w6 in the scorecard harness).
- Tiny links (musl, archive-01, shared-dso) cost about 0.13 ms (4-5%) more.
  The cause is about 50 more page faults on `.text`, about 912 against 861.
  The converted code spreads the code a tiny link runs over more fault-around
  windows. The extra code is more generic instantiations, `temp_root` bodies
  and newly split `*_in` helpers. Turning off the rayon-core
  blocking-section check changes nothing.

## Phase B measurements (2026-12-12, against main 99478c9039)

- Cross-arch fresh links match main byte for byte; all 18 relinks are
  identical and run under qemu.
- The workspace suite fails only the four tests that fail on main.
- Large links are unchanged (clang, chrome, libmergedlo and godot README
  links; w6 and zed-debug in the scorecard harness).
- The tiny-link cost was code layout, not the migration's code: the
  migration renamed hot functions (new crates, new generic
  instantiations), so the committed hot-function order
  (`crates/bald/symbol-order/`) matched fewer of them and a musl link
  faulted 907 times against main's 863. Appending the newly sampled
  functions (b833a67a42) brought it to 791. Against main with its list
  refreshed the same way (796 faults), musl and archive-01 are at parity
  (1.002x, 1.004x); against main as committed, tiny links are 2-6%
  faster. After a large rename or crate split, re-sample the order
  (`scripts/symbol-order.py`) and append what it no longer covers.

## Real roots after Phase B (2026-12-12)

Outside `bald-par` and `bald-test-support-par`, `Par::enter`,
`Par::install`, `Par::broadcast` and `Par::spawn_on` appear only at:
the binaries' `main` (`bald`, `bald-elf`, `bald-pe`, `bald-macho`,
`bald-elf-equiv`) and the Wasm command line (`bald-wasm/src/driver.rs`);
`bald_execution::install` (command-line and embedded-library links);
the pools links build and install (`bald-pool`'s `install_one_shot`,
`bald-elf-driver`'s link stages, `bald-native-runtime`, `bald-macho-driver`,
`bald-elf-replace-again`'s sized pool, `bald-wasm-load`'s archive pool,
`bald-wasm-frontend`'s fast relink, `bald-pe-write-link`'s background
pools); work on threads of its own (`bald-macho-finish-emit`,
`bald-macho-patch-pages`, `bald-pe-write-link`, `bald-pe-driver-finish`,
`bald-relink-strategy`, `bald-input`'s large-stack expansion); and one
test helper (`bald-jobserver-unix`). `grep -rn "Par::enter\|Par::install\|Par::broadcast\|spawn_on" crates --include=*.rs`
lists them; each carries an `#[expect(.., reason = "a root: ..")]`.

## Waiting on a channel or thread for queued work

The type checker does not see a plain `recv` or `join` that waits for work
in a pool. One such wait hung Mach-O links; reviews for others found one
in PE links and one in WebAssembly links that could:

- A worker must not block on a job it queued itself. Rayon may wake nobody
  for a job pushed to the pusher's own queue and leaves it to the pusher.
  Claim the job and run it when no worker has started it
  (`bald-output-clone`'s `Pending`), or call `par.yield_local()` before
  blocking (`bald-macho-write`'s `next_gathered`, and the archive parses of
  `bald-wasm-archive`'s `Pending`).
- A job must not block on another job of the same pool: a worker that waits
  for part of the second may take the first, which then waits for work below
  it on its own stack. Wait on a thread outside the pool, before entering it
  (`bald-pe-write-record`'s `archives`).
